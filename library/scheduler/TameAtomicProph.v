From CRIS.scheduler Require Export TameAtomic.
From CRIS.iris_system Require Import atomic.
From CRIS.prophecy Require Import ProphecyHeader ProphecyStream ProphecyA.
From CRIS.scheduler Require Import SchA SchTactics.
From stdpp Require Import streams.

Definition tame_update_proph {Σ : GRA} {X Obs : Type}
    (mn : string) (id : Prophecy.ID) (obs : Any.t -> Obs)
    (P Q : X -> Any.t -> iProp Σ) : fbody := λ arg,
  yield_iter (λ arg,
    abt <- trigger (Choose bool);;
    res <- trigger (Choose Σ);;
    if abt : bool
    then
      trigger (Guarantee (∀ x, P x arg ==∗ Own res ∗ P x arg));;;
      trigger (AssumeRes res);;;
      Ret (inl arg)
    else
      ret <- trigger (Choose Any.t);;
      trigger (Guarantee (∀ x, P x arg ==∗ Own res ∗ Q x ret));;;
      trigger (AssumeRes res);;;
      _ <- trigger (Call (Prophecy.resolve mn).1 (id, (obs ret)↑↑)↑);;
      Ret (inr ret)
  ) arg.

(* Keep the supported target head recognizable by [tForceT] after [cNormT]. *)
#[global] Typeclasses Opaque tame_update_proph.

Definition tame_update_proph_opt {Σ : GRA} {X Obs : Type}
    (mn : string) (id : Prophecy.ID) (obs : Any.t -> option Obs)
    (P Q : X -> Any.t -> iProp Σ) : fbody := fun arg =>
  yield_iter (fun arg =>
    abt <- trigger (Choose bool);;
    res <- trigger (Choose Σ);;
    if abt : bool
    then
      trigger (Guarantee (∀ x, P x arg ==∗ Own res ∗ P x arg));;;
      trigger (AssumeRes res);;;
      Ret (inl arg)
    else
      ret <- trigger (Choose Any.t);;
      trigger (Guarantee (∀ x, P x arg ==∗ Own res ∗ Q x ret));;;
      trigger (AssumeRes res);;;
      (match obs ret with
       | Some observed =>
           _ <- trigger (Call (Prophecy.resolve mn).1 (id, observed↑↑)↑);;
           Ret tt
       | None => Ret tt
       end);;;
      Ret (inr ret)
  ) arg.

Definition tame_proph_opt_pre
    `{!crisG Γ Σ α β τ Hinv Hsub, !prophGS}
    {X Obs : Type} `{Inhabited Obs}
    (id : Prophecy.ID) (obs : Any.t -> option Obs)
    (Q : X -> Any.t -> iProp Σ) (x : X)
    (state : option (stream Obs)) : iProp Σ :=
  match state with
  | Some str => stream_proph id str
  | None => □ (∀ ret, Q x ret -∗ Q x ret ∗ ⌜obs ret = None⌝)
  end%I.

Definition tame_proph_opt_post
    `{!crisG Γ Σ α β τ Hinv Hsub, !prophGS}
    {Obs : Type} `{Inhabited Obs}
    (id : Prophecy.ID) (obs : Any.t -> option Obs)
    (state : option (stream Obs)) (ret : Any.t) : iProp Σ :=
  match state with
  | Some str =>
      match obs ret with
      | Some observed =>
          (⌜shead str = observed⌝ ∗ stream_proph id (stail str))%I
      | None => stream_proph id str
      end
  | None => ⌜obs ret = None⌝%I
  end.

Lemma tame_update_proph_opt_tgt_rr_au
    `{!crisG Γ Σ α β τ Hinv Hsub, !stateGS Σ, !schGS, !prophGS}
    {X Obs R_s R_t : Type} `{Inhabited Obs}
    (mn : string) (sp_proph : specmap) (id : Prophecy.ID)
    (obs : Any.t -> option Obs)
    (P Q : X -> Any.t -> iProp Σ) (R : iProp Σ) (arg : Any.t)
    fls flt Ist E g RR ps pt
    (ktr_s : unit -> itree crisE R_s) (ktr_t : Any.t -> itree crisE R_t)
    (msk_s msk_t : emask) (sp_s sp_t : specmap) :
  sp_s.1 !! fid SchHdr.yield = None ->
  sp_t.1 !! fid SchHdr.yield = None ->
  sp_t.1 !! fid (Prophecy.resolve mn) = None ->
  flt !! fid (Prophecy.resolve mn) =
    Some (SB.sandbox_body
      (msk_scp [] (CFilter.msk_filter_in ∅ msk_true),
        SModTr.trans_fnsem sp_proph
          (fsp_some ProphecyA.resolve_spec, fbody_trivial))) ->
  tame_update_msk msk_t ->
  img_msk (msk_scp [] (CFilter.msk_filter_in ∅ msk_true)) ->
  msk_t _ (subevent _ (Call SchHdr.yield.1 ()↑)) ->
  (forall ret observed, obs ret = Some observed ->
    msk_t _ (subevent _
      (Call (Prophecy.resolve mn).1 (id, observed↑↑)↑))) ->
  Ist ∗
  R ∗
  (∃ n,
    AU <{ ∀∀ _ : unit, Ist ∗ R,
          ∃∃ (xstate : X * option (stream Obs)),
            P xstate.1 arg ∗
            tame_proph_opt_pre id obs Q xstate.1 xstate.2 }>
      @ n, E, E, ∅
      <{ ∀∀ ret,
        Q xstate.1 ret ∗ tame_proph_opt_post id obs xstate.2 ret,
        COMM wsim fls flt Ist (E, E) g R_s R_t RR true true
          (⇓sbox(msk_s) (⇓smod(sp_s) 𝒴) >>= ktr_s)
          (⇓sbox(msk_t) (⇓smod(sp_t) 𝒴) >>=
            (fun _ => ⇓sbox(msk_t) (⇓smod(sp_t) (Ret ret)) >>= ktr_t)) }>)%I ⊢
  wsim fls flt Ist (E, E) g R_s R_t RR ps pt
    (⇓sbox(msk_s) (⇓smod(sp_s) 𝒴) >>= ktr_s)
    (⇓sbox(msk_t)
      (⇓smod(sp_t) (tame_update_proph_opt mn id obs P Q arg)) >>= ktr_t).
Proof.
  iIntros (HyS HyT HyProphT Hresolve Hmsk Hresolve_msk HyTcall HprophCall)
    "[IST [HR [%n AU]]]".
  destruct Hmsk as [Hchoose [HassumeRes Hguarantee]].
  rewrite /tame_update_proph_opt.
  iApply wsim_reset. cCoind CIH g' Hg' with n.
  iIntros "[IST [HR AU]]".
  rewrite unfold_yield_iter.
  cStepsT.
  iApply wsim_yield_tgt_rr; [done|done|done|].
  iSplitL "IST"; first iFrame.
  iIntros "IST".
  cStepsT.
  iMod "AU" as "AU".
  iMod ("AU" $! tt with "[IST HR]")
    as (xstate) "[[HP HprophState] AU]".
  { iFrame. }
  destruct xstate as [x prophState].
  destruct _q.
  - cStepsT.
    iDestruct "AU" as "[AU _]".
    iMod ("GRT" $! x with "HP") as "[Hres HP]".
    cForceT. iFrame "Hres".
    cStepsT.
    iMod ("AU" with "[HP HprophState]") as "[[IST HR] AU]";
      first iFrame.
    replace_t; cycle 1.
    { cByCoind CIH. iFrame. }
    symmetry; hnorm_itr.
  - cStepsT.
    iDestruct "AU" as "[_ AU]".
    iMod ("GRT" $! x with "HP") as "[Hres HQ]".
    cForceT. iFrame "Hres".
    destruct prophState as [str|].
    + destruct (obs _q) as [observed|] eqn:Hobs.
      * cStepsT.
        rewrite HyProphT /=.
        cStepsT.
        rewrite (HprophCall _q observed Hobs) /=.
        iPoseProof (stream_proph_resolve_open id str observed
          with "HprophState") as "Hopen".
        iDestruct "Hopen" as (rs) "[Hp HcloseProph]".
        cInlineT.
        cForceT (_, stream_proph_resolve_arg str rs observed).
        cForcesT.
        iSplitL "Hp".
        { repeat iSplit; eauto. }
        cStepsT.
        iDestruct "GRT" as "[-> [[-> %Hconsistent] Hp]]".
        iPoseProof ("HcloseProph" $! Hconsistent with "Hp")
          as "[%Hhead Hproph]".
        cStepsT.
        iMod ("AU" with "[HQ Hproph]") as "[% [_ >AU]]".
        { iFrame. rewrite /tame_proph_opt_post Hobs /=. iFrame. done. }
        iApply wsim_mono_knowledge; last first.
        { iApply "AU". }
        { iIntros (???????) "?"; iApply Hg'; done. }
      * cStepsT.
        iMod ("AU" with "[HQ HprophState]") as "[% [_ >AU]]".
        { iFrame. rewrite /tame_proph_opt_post Hobs /=. iFrame. }
        iApply wsim_mono_knowledge; last first.
        { iApply "AU". }
        { iIntros (???????) "?"; iApply Hg'; done. }
    + iPoseProof ("HprophState" $! _q with "HQ") as "[HQ %Hobs]".
      rewrite Hobs. cStepsT.
      iMod ("AU" with "[HQ]") as "[% [_ >AU]]".
      { iFrame. rewrite /tame_proph_opt_post /=. done. }
      iApply wsim_mono_knowledge; last first.
      { iApply "AU". }
      { iIntros (???????) "?"; iApply Hg'; done. }
Qed.

Lemma tame_update_proph_tgt_au
    `{!crisG Γ Σ α β τ Hinv Hsub, !stateGS Σ, !schGS, !prophGS}
    {X Obs R_s R_t : Type} `{Inhabited Obs}
    (mn : string) (sp_proph : specmap) (id : Prophecy.ID) (str : stream Obs)
    (obs : Any.t -> Obs)
    (P Q : X -> Any.t -> iProp Σ) (arg : Any.t)
    fls flt Ist E g RR ps pt
    (mtid stid : nat)
    (ktr_s : unit -> itree crisE R_s) (ktr_t : Any.t -> itree crisE R_t)
    (msk_s msk_t : emask) (sp_s sp_t : specmap) :
  sp_s.1 !! fid SchHdr.yield = fsp_some (SchA.yield_spec E) ->
  sp_t.1 !! fid SchHdr.yield = None ->
  sp_t.1 !! fid (Prophecy.resolve mn) = None ->
  flt !! fid (Prophecy.resolve mn) =
    Some (SB.sandbox_body
      (msk_scp [] (CFilter.msk_filter_in ∅ msk_true),
        SModTr.trans_fnsem sp_proph
          (fsp_some ProphecyA.resolve_spec, fbody_trivial))) ->
  tame_update_msk msk_t ->
  img_msk (msk_scp [] (CFilter.msk_filter_in ∅ msk_true)) ->
  msk_t _ (subevent _ (Call SchHdr.yield.1 ()↑)) ->
  (∀ ret, msk_t _ (subevent _
    (Call (Prophecy.resolve mn).1 (id, (obs ret)↑↑)↑))) ->
  Ist ∗
  Tid mtid stid ∗
  (∃ n,
    AU <{ ∃∃ x, P x arg ∗ stream_proph id str }>
      @ n, E, E, ∅
      <{ ∀∀ ret,
        Q x ret ∗ ⌜shead str = obs ret⌝ ∗ stream_proph id (stail str),
        COMM
          Ist -∗
          Tid mtid stid -∗
          wsim fls flt Ist (E, E) g R_s R_t RR true true
            (⇓sbox(msk_s) (⇓smod(sp_s) 𝒴) >>= ktr_s)
            (ktr_t ret) }>)%I ⊢
  wsim fls flt Ist (E, E) g R_s R_t RR ps pt
    (⇓sbox(msk_s) (⇓smod(sp_s) 𝒴) >>= ktr_s)
    (⇓sbox(msk_t) (⇓smod(sp_t) (tame_update_proph mn id obs P Q arg)) >>= ktr_t).
Proof.
  iIntros (HyS HyT HyProphT Hresolve Hmsk Hresolve_msk HyTcall HprophCall)
    "[IST [TID [%n AU]]]".
  destruct Hmsk as [Hchoose [HassumeRes Hguarantee]].
  rewrite /tame_update_proph.
  iApply wsim_reset. cCoind CIH g' Hg' with n.
  iIntros "[IST [TID AU]]".
  rewrite unfold_yield_iter.
  cStepsT. sYields.
  iMod "AU" as "AU".
  iMod ("AU" $! tt with "[$]") as (x) "[[HP Hproph] AU]".
  destruct _q.
  - cStepsT.
    iDestruct "AU" as "[AU _]".
    iMod ("GRT" $! x with "HP") as "[Hres HP]".
    cForceT. iFrame "Hres".
    cStepsT.
    iMod ("AU" with "[HP Hproph]") as "[_ AU]"; first iFrame.
    replace_t; cycle 1.
    { cByCoind CIH. iFrame. }
    symmetry; hnorm_itr.
  - cStepsT.
    iDestruct "AU" as "[_ AU]".
    iMod ("GRT" $! x with "HP") as "[Hres HQ]".
    cForceT. iFrame "Hres".
    cStepsT.
    rewrite HyProphT /=.
    cStepsT.
    rewrite (HprophCall _q) /=.
    iPoseProof (stream_proph_resolve_open id str (obs _q) with "Hproph") as "Hopen".
    iDestruct "Hopen" as (rs) "[Hp HcloseProph]".
    cInlineT.
    cForceT (_, stream_proph_resolve_arg str rs (obs _q)).
    cForcesT.
    iSplitL "Hp".
    { repeat iSplit; eauto. }
    cStepsT.
    iDestruct "GRT" as "[-> [[-> %Hconsistent] Hp]]".
    iPoseProof ("HcloseProph" $! Hconsistent with "Hp") as "[%Hhead Hproph]".
    cStepsT.
    iMod ("AU" with "[HQ Hproph]") as "[% [_ >AU]]".
    { iFrame. done. }
    sYields. cStepsT.
    iApply wsim_mono_knowledge; last first.
    { iApply ("AU" with "IST TID"). }
    { iIntros (???????) "?"; iApply Hg'; done. }
Qed.

Lemma tame_update_proph_tgt_rr_au
    `{!crisG Γ Σ α β τ Hinv Hsub, !stateGS Σ, !schGS, !prophGS}
    {X Obs R_s R_t : Type} `{Inhabited Obs}
    (mn : string) (sp_proph : specmap) (id : Prophecy.ID)
    (obs : Any.t -> Obs)
    (P Q : X -> Any.t -> iProp Σ) (arg : Any.t)
    fls flt Ist E g RR ps pt
    (ktr_s : unit -> itree crisE R_s) (ktr_t : Any.t -> itree crisE R_t)
    (msk_s msk_t : emask) (sp_s sp_t : specmap) :
  sp_s.1 !! fid SchHdr.yield = None ->
  sp_t.1 !! fid SchHdr.yield = None ->
  sp_t.1 !! fid (Prophecy.resolve mn) = None ->
  flt !! fid (Prophecy.resolve mn) =
    Some (SB.sandbox_body
      (msk_scp [] (CFilter.msk_filter_in ∅ msk_true),
        SModTr.trans_fnsem sp_proph
          (fsp_some ProphecyA.resolve_spec, fbody_trivial))) ->
  tame_update_msk msk_t ->
  img_msk (msk_scp [] (CFilter.msk_filter_in ∅ msk_true)) ->
  msk_t _ (subevent _ (Call SchHdr.yield.1 ()↑)) ->
  (∀ ret, msk_t _ (subevent _
    (Call (Prophecy.resolve mn).1 (id, (obs ret)↑↑)↑))) ->
  Ist ∗
  (∃ n,
    AU <{ ∀∀ _ : unit, Ist,
          ∃∃ (xstr : X * stream Obs), P xstr.1 arg ∗ stream_proph id xstr.2 }>
      @ n, E, E, ∅
      <{ ∀∀ ret,
        Q xstr.1 ret ∗ ⌜shead xstr.2 = obs ret⌝ ∗ stream_proph id (stail xstr.2),
        COMM wsim fls flt Ist (E, E) g R_s R_t RR true true
          (⇓sbox(msk_s) (⇓smod(sp_s) 𝒴) >>= ktr_s)
          (⇓sbox(msk_t) (⇓smod(sp_t) 𝒴) >>=
            (λ _, ⇓sbox(msk_t) (⇓smod(sp_t) (Ret ret)) >>= ktr_t)) }>)%I ⊢
  wsim fls flt Ist (E, E) g R_s R_t RR ps pt
    (⇓sbox(msk_s) (⇓smod(sp_s) 𝒴) >>= ktr_s)
    (⇓sbox(msk_t) (⇓smod(sp_t) (tame_update_proph mn id obs P Q arg)) >>= ktr_t).
Proof.
  iIntros (HyS HyT HyProphT Hresolve Hmsk Hresolve_msk HyTcall HprophCall)
    "[IST [%n AU]]".
  destruct Hmsk as [Hchoose [HassumeRes Hguarantee]].
  rewrite /tame_update_proph.
  iApply wsim_reset. cCoind CIH g' Hg' with n.
  iIntros "[IST AU]".
  rewrite unfold_yield_iter.
  cStepsT.
  iApply wsim_yield_tgt_rr; [done|done|done|].
  iSplitL "IST"; first iFrame.
  iIntros "IST".
  cStepsT.
  iMod "AU" as "AU".
  iMod ("AU" $! tt with "IST") as (xstr) "[[HP Hproph] AU]".
  destruct xstr as [x str].
  destruct _q.
  - cStepsT.
    iDestruct "AU" as "[AU _]".
    iMod ("GRT" $! x with "HP") as "[Hres HP]".
    cForceT. iFrame "Hres".
    cStepsT.
    iMod ("AU" with "[HP Hproph]") as "[IST AU]"; first iFrame.
    replace_t; cycle 1.
    { cByCoind CIH. iFrame. }
    symmetry; hnorm_itr.
  - cStepsT.
    iDestruct "AU" as "[_ AU]".
    iMod ("GRT" $! x with "HP") as "[Hres HQ]".
    cForceT. iFrame "Hres".
    cStepsT.
    rewrite HyProphT /=.
    cStepsT.
    rewrite (HprophCall _q) /=.
    iPoseProof (stream_proph_resolve_open id str (obs _q) with "Hproph") as "Hopen".
    iDestruct "Hopen" as (rs) "[Hp HcloseProph]".
    cInlineT.
    cForceT (_, stream_proph_resolve_arg str rs (obs _q)).
    cForcesT.
    iSplitL "Hp".
    { repeat iSplit; eauto. }
    cStepsT.
    iDestruct "GRT" as "[-> [[-> %Hconsistent] Hp]]".
    iPoseProof ("HcloseProph" $! Hconsistent with "Hp") as "[%Hhead Hproph]".
    cStepsT.
    iMod ("AU" with "[HQ Hproph]") as "[% [_ >AU]]".
    { iFrame. done. }
    iApply wsim_mono_knowledge; last first.
    { iApply "AU". }
    { iIntros (???????) "?"; iApply Hg'; done. }
Qed.

(* Open a target prophecy-backed tame update through the same [tForceT]
   dispatcher as an ordinary tame update. *)
Local Ltac tApplyTameUpdateProph :=
  iApply tame_update_proph_tgt_rr_au;
  [ by simpl_sp
  | by simpl_sp
  | by simpl_sp
  | solve [prove_inline_cond | simpl_map | prove_sb_cond | ss]
  | solve_msk
  | solve_msk
  | solve_msk
  | intros; solve_msk
  | iFrame; iExists 0; iAuIntro; rewrite atomic_acc_equiv_simple
  ].

Ltac tForceTProphUpdate strict hd ::=
  lazymatch hd with
  | @tame_update_proph => tApplyTameUpdateProph
  | _ =>
      lazymatch strict with
      | true => fail 1 "tForceT: target head is not a supported tame update"
      | false => idtac
      end
  end.
