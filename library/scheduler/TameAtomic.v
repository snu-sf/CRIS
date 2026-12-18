From CRIS.common Require Export CRIS.
From CRIS.scheduler Require Export SchHeader.
From CRIS.iris_system Require Import atomic.
From CRIS.scheduler Require Import SchA SchTactics.

Definition tame_triple {Σ : GRA} {X Y : Type}
    (P : X → Any.t → iProp Σ) (Q : X → Y → Any.t → iProp Σ)
    (body : Any.t → itree crisE Y) : fbody := λ arg,
  res <- trigger (Choose Σ);;
  R <- trigger (Choose (X → iProp Σ));;
  trigger (Guarantee (∀ x, P x arg ==∗ Own res ∗ R x));;;
  trigger (AssumeRes res);;;
  y <- body arg;;
  ret <- trigger (Choose Any.t);;
  trigger (Guarantee (∀ x, R x ==∗ Q x y ret));;;
  Ret ret.
#[global] Typeclasses Opaque tame_triple.

Lemma tame_triple_src `{!crisG Γ Σ α β τ Hinv Hsub, !stateGS Σ}
    {X Y : Type} (P : X → Any.t → iProp Σ)
    (Q : X → Y → Any.t → iProp Σ) (body : Any.t → itree crisE Y) (arg : Any.t)
    fls flt Ist E1 E2 g {R_t} RR ps pt msk_s sp_s itt :
  (∃ (R1 : iProp Σ) (R2 : X → iProp Σ),
    (∀ x, P x arg ==∗ R1 ∗ R2 x) ∗
    precise R1 ∗
    (R1 -∗
      wsim fls flt Ist (E1, E2) g Y R_t
        (λ y ret_t, ∃ ret,
          (∀ x, R2 x ==∗ Q x y ret) ∗ RR ret ret_t)
        true pt
        (⇓sbox(msk_s) (⇓smod(sp_s) (body arg)))
        itt)) ⊢
  wsim fls flt Ist (E1, E2) g Any.t R_t RR ps pt
    (⇓sbox(msk_s) (⇓smod(sp_s) (tame_triple P Q body arg)))
    itt.
Proof.
  iIntros "[%R1 [%R2 [HP [[%res #[HR HR2]] Cont]]]]".
  rewrite /tame_triple. cNormS. try rewrite orb_true_r. cForceS res.
  try rewrite orb_true_r; cForceS R2. try rewrite orb_true_r; cForceS.
  iSplitL "HP".
  { iIntros (x) "P"; iMod ("HP" with "P") as "[? $]". by iApply "HR2". }
  try rewrite orb_true_r; cStepS. iMod ("HR" with "[$]") as "R1".
  replace_t.
  { symmetry. apply bind_ret_r. }
  iApply (wsim_bind with "[Cont R1]").
  iSplitL "Cont R1"; first (iApply "Cont"; iFrame).
  iIntros (y ret_t) "[%ret [Hpost HRR]]".
  cNormS. try rewrite orb_true_r. cForceS ret. cForcesS.
  iSplitL "Hpost"; first iFrame.
  cStepsS. iApply wsim_ret. iFrame.
Qed.

Lemma tame_triple_src_pure `{!crisG Γ Σ α β τ Hinv Hsub, !stateGS Σ}
    {X Y : Type} (R : Prop)
    (P : X → Any.t → iProp Σ) (Q : X → Y → Any.t → iProp Σ)
    (body : Any.t → itree crisE Y) (arg : Any.t)
    fls flt Ist E1 E2 g {R_t} RR ps pt msk_s sp_s itt :
  (∀ x, P x arg ==∗ ⌜R⌝) ∗
  (⌜R⌝ -∗
    wsim fls flt Ist (E1, E2) g Any.t R_t RR ps pt
      (⇓sbox(msk_s) (⇓smod(sp_s) (tame_triple P Q body arg)))
      itt) ⊢
  wsim fls flt Ist (E1, E2) g Any.t R_t RR ps pt
    (⇓sbox(msk_s) (⇓smod(sp_s) (tame_triple P Q body arg)))
    itt.
Proof.
  iIntros "[PR Cont]".
  destruct (classic R); [iApply "Cont"; eauto|].
  iApply tame_triple_src.
  iExists (⌜False⌝)%I, (λ _ : X, True%I).
  iSplitL "PR".
  { iIntros (x) "P". iMod ("PR" with "P") as "%"; done. }
  iSplitR; first iApply precise_pure.
  iIntros "[]".
Qed.

Lemma tame_triple_tgt `{!crisG Γ Σ α β τ Hinv Hsub, !stateGS Σ}
    {X Y : Type} (P : X → Any.t → iProp Σ)
    (Q : X → Y → Any.t → iProp Σ) (body : Any.t → itree crisE Y)
    (arg : Any.t) (x : X)
    fls flt Ist E1 E2 g {R_s R_t} RR ps pt
    (its : itree crisE R_s) msk_t sp_t ktr_t :
  P x arg -∗
  (∀ R,
    R x -∗
      wsim fls flt Ist (E1, E2) g R_s R_t RR ps true
      its
      (y <- ⇓sbox(msk_t) (⇓smod(sp_t) (body arg));;
       ret <- trigger (Choose Any.t);;
       trigger (Guarantee (∀ x, R x ==∗ Q x y ret));;;
       ktr_t ret)) -∗
  wsim fls flt Ist (E1, E2) g R_s R_t RR ps pt
    its
    (⇓sbox(msk_t) (⇓smod(sp_t) (tame_triple P Q body arg)) >>= ktr_t).
Proof.
  iIntros "HP Hcont".
  rewrite /tame_triple.
  rewrite SRed.bind SBRed.bind SRed.core SBRed.vis /= orb_true_r
    vis_trigger bind_bind.
  cStepsT.
  try rewrite orb_true_r.
  cStepsT.
  try rewrite orb_true_r.
  cStepsT.
  iMod ("GRT" $! x with "HP") as "[Hres HR]".
  try rewrite orb_true_r.
  iApply wsim_assume_res_tgt. iFrame "Hres".
  cStepsT.
  replace_t; last (iApply ("Hcont" with "HR")).
  f_equal; extensionality y.
  rewrite SRed.bind SBRed.bind SRed.core SBRed.vis /= orb_true_r
    vis_trigger bind_bind.
  rewrite !bind_bind.
  f_equal; extensionality ret.
  rewrite SBRed.ret bind_ret_l.
  rewrite SRed.bind SBRed.bind SRed.ag SBRed.vis /= orb_true_r
    vis_trigger bind_bind.
  rewrite !bind_bind.
  f_equal; extensionality u; destruct u.
  rewrite SBRed.ret bind_ret_l SRed.ret SBRed.ret bind_ret_l.
  reflexivity.
Qed.

Lemma tame_triple_both `{!crisG Γ Σ α β τ Hinv Hsub, !stateGS Σ}
    {X Ys Yt : Type} (Ps Pt : X → Any.t → iProp Σ)
    (Qs : X → Ys → Any.t → iProp Σ)
    (Qt : X → Yt → Any.t → iProp Σ)
    (body_s : Any.t → itree crisE Ys) (body_t : Any.t → itree crisE Yt)
    (arg_s arg_t : Any.t) fls flt Ist E1 E2 g RR ps pt
    msk_s sp_s msk_t sp_t :
  (∀ x, Ps x arg_s ==∗ Pt x arg_t) ∗
  wsim fls flt Ist (E1, E2) g Ys Yt
    (λ ys yt, ∀ ret_t, ∃ ret_s,
      (∀ x, Qt x yt ret_t ==∗ Qs x ys ret_s) ∗
      RR ret_s ret_t)
    true true
    (⇓sbox(msk_s) (⇓smod(sp_s) (body_s arg_s)))
    (⇓sbox(msk_t) (⇓smod(sp_t) (body_t arg_t))) ⊢
  wsim fls flt Ist (E1, E2) g Any.t Any.t RR ps pt
    (⇓sbox(msk_s) (⇓smod(sp_s) (tame_triple Ps Qs body_s arg_s)))
    (⇓sbox(msk_t) (⇓smod(sp_t) (tame_triple Pt Qt body_t arg_t))).
Proof.
  iIntros "[Hpre Hbody]".
  rewrite /tame_triple.
  rewrite SRed.bind SBRed.bind SRed.core SBRed.vis /= orb_true_r
    vis_trigger bind_bind.
  cStepsT. try rewrite orb_true_r. cStepsT. try rewrite orb_true_r. cStepsT.
  rename _q into res. rename _q0 into R. iRename "GRT" into "Htpre".
  cNormS. try rewrite orb_true_r. cForceS res.
  try rewrite orb_true_r. cForceS R.
  try rewrite orb_true_r. cForceS. iSplitL "Hpre Htpre".
  { iIntros (x) "Hps".
    iMod ("Hpre" with "Hps") as "Hpt".
    iApply ("Htpre" with "Hpt"). }
  try rewrite orb_true_r. cStepS. iRename "ASM" into "Hres".
  cNormT. iApply wsim_assume_res_tgt. iFrame "Hres".
  cNormS. cNormT. iApply (wsim_bind with "[Hbody]").
  iSplitL "Hbody"; first iFrame.
  iIntros (ys yt) "Hpost".
  cNormS. cNormT. try rewrite !orb_true_r.
  cStepT.
  iDestruct ("Hpost" $! _q) as (ret_s) "[Hpost HRR]".
  cForceS ret_s. cStepsT. cForcesS. iSplitL "Hpost GRT".
  { iIntros (x) "HR".
    iMod ("GRT" $! x with "HR") as "HQt".
    iApply ("Hpost" $! x with "HQt"). }
  cStepsS; cStepsT. iApply wsim_ret. iFrame.
Qed.

Definition fbody_trivial_yield {Σ : GRA} : fbody := λ _arg,
  𝒴;;; trigger (Choose Any.t).

Definition tame_update {Σ : GRA} {X : Type}
    (P Q : X → Any.t → iProp Σ) : fbody := λ arg,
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
      Ret (inr ret)
  ) arg.
#[global] Typeclasses Opaque tame_update.

Definition tame_update_msk `{Σ : GRA} (msk : emask) : Prop :=
  (∀ T, msk _ (subevent _ (Choose T)) = true)
  ∧ (∀ P, msk _ (subevent _ (AssumeRes P)) = true)
  ∧ (∀ P, msk _ (subevent _ (Guarantee P)) = true).

Lemma img_msk_tame_update_msk `{Σ : GRA} (msk : emask) :
  img_msk msk → tame_update_msk msk.
Proof.
  intros [_ [Hchoose [_ [HassumeRes Hguarantee]]]].
  repeat split; eauto.
Qed.

Lemma tame_update_prepend_yield_src
    `{!crisG Γ Σ α β τ Hinv Hsub, !stateGS Σ}
    {X R_s R_t : Type}
    (P Q : X → Any.t → iProp Σ) (arg : Any.t)
    fls flt Ist E1 E2 g RR ps pt msk_s sp_s itt
    (ktr_s : Any.t → itree crisE R_s) :
  wsim fls flt Ist (E1, E2) g R_s R_t RR ps pt
    (⇓sbox(msk_s) (⇓smod(sp_s) 𝒴);;;
     ⇓sbox(msk_s) (⇓smod(sp_s) (tame_update P Q arg)) >>= ktr_s)
    itt ⊢
  wsim fls flt Ist (E1, E2) g R_s R_t RR ps pt
    (⇓sbox(msk_s) (⇓smod(sp_s) (tame_update P Q arg)) >>= ktr_s)
    itt.
Proof.
  iIntros "SIM". rewrite /tame_update unfold_yield_iter.
  cNormS. iApply wsim_yy_y.
  eapply eq_ind; first iApply "SIM".
  repeat f_equal; extensionalities; etrans; first hnorm_itr; auto.
Qed.

(* Simulate identical source and target updates in lockstep. *)
(* TODO : generalize this to different pre- and postconditions *)
Lemma tame_update_both
    `{!crisG Γ Σ α β τ Hinv Hsub, !stateGS Σ, !schGS}
    {X R_s R_t : Type}
    (P Q : X → Any.t → iProp Σ) (arg : Any.t)
    fls flt Ist E g RR ps pt
    (ktr_s : Any.t → itree crisE R_s)
    (ktr_t : Any.t → itree crisE R_t)
    (msk_s msk_t : emask) (sp_s sp_t : specmap) :
  sp_s.1 !! fid SchHdr.yield = None →
  sp_t.1 !! fid SchHdr.yield = None →
  msk_t _ (subevent _ (Call SchHdr.yield.1 ()↑)) →
  Ist ∗
  (∀ ret,
    Ist -∗
    wsim fls flt Ist (E, E) g R_s R_t RR true true
      (ktr_s ret)
      (ktr_t ret)) ⊢
  wsim fls flt Ist (E, E) g R_s R_t RR ps pt
    (⇓sbox(msk_s) (⇓smod(sp_s) (tame_update P Q arg)) >>= ktr_s)
    (⇓sbox(msk_t) (⇓smod(sp_t) (tame_update P Q arg)) >>= ktr_t).
Proof.
  iIntros (HyS HyT HyTcall) "[IST Cont]".
  rewrite /tame_update.
  iApply wsim_reset. cCoind CIH g' Hg' with ps pt.
  specialize (CIH ps pt).
  iIntros "[IST Cont]".
  rewrite !unfold_yield_iter. cNormS; cNormT.
  iApply wsim_yield_tgt_rr; [done|done|done|].
  iSplitL "IST"; first iFrame.
  iIntros "IST".
  iApply wsim_yield_src.
  cStepsS; cStepsT.
  cForceS _q.
  cStepsS. destruct _q.
  - (* abort *)
    cStepT. cForceS _q0. cForcesS.
    iSplitL "GRT".
    { iIntros (x) "HP". iApply ("GRT" $! x with "HP"). }
    cStepS. iApply wsim_assume_res_tgt. iFrame "ASM".
    cStepsS; cStepsT.
    replace_s; cycle 1.
    { replace_t; cycle 1.
      { cByCoind CIH. iFrame. }
      symmetry; hnorm_itr. }
    symmetry; hnorm_itr.
  - (* commit *)
    cStepsT. cForceS _q0. cForceS _q. cForcesS.
    iSplitL "GRT".
    { iIntros (x) "HP". iApply ("GRT" $! x with "HP"). }
    cStepS. iApply wsim_assume_res_tgt. iFrame "ASM".
    cStepsS; cStepsT.
    sYield. sYieldS. cStepsS; cStepsT.
    iApply wsim_mono_knowledge; last first.
    { iApply ("Cont" $! _q with "IST"). }
    { iIntros (???????) "?"; iApply Hg'; done. }
Qed.

Lemma tame_update_src_commit
    `{!crisG Γ Σ α β τ Hinv Hsub, !stateGS Σ}
    {X R_s R_t : Type}
    (P Q : X → Any.t → iProp Σ) (arg ret : Any.t)
    fls flt Ist E1 E2 g RR ps pt msk_s sp_s itt
    (ktr_s : Any.t → itree crisE R_s) :
  (∃ R1 : iProp Σ,
    precise R1 ∗
    (∀ x, P x arg ==∗ R1 ∗ Q x ret) ∗
    (R1 -∗
      wsim fls flt Ist (E1, E2) g R_s R_t RR true pt
        (⇓sbox(msk_s) (⇓smod(sp_s) 𝒴);;; ktr_s ret)
        itt)) ⊢
  wsim fls flt Ist (E1, E2) g R_s R_t RR ps pt
    (ret0 <- ⇓sbox(msk_s) (⇓smod(sp_s) (tame_update P Q arg));;
     ktr_s ret0)
    itt.
Proof.
  iIntros "[%R1 [#Hprec [HP Cont]]]".
  rewrite /tame_update.
  rewrite unfold_yield_iter.
  cStepsS. sYieldS.
  cNormS. try rewrite orb_true_r. cForceS false.
  iDestruct "Hprec" as "[%res #[Hres1 Hres2]]".
  try rewrite orb_true_r. cForceS res.
  try rewrite orb_true_r. cForceS ret.
  try rewrite orb_true_r. cForceS.
  iSplitL "HP".
  { iIntros (x) "HPx". iMod ("HP" with "HPx") as "[HR1 HQ]".
    iSplitL "HR1"; [by iApply "Hres2"|done]. }
  try rewrite orb_true_r. cStepS.
  iMod ("Hres1" with "[$]") as "R1".
  eapply eq_ind; first iApply ("Cont" with "R1").
  repeat f_equal; extensionalities; symmetry; etrans; first hnorm_itr; reflexivity.
Qed.

(* lemma for target-side tamed updates *)
Lemma tame_update_tgt
    `{!crisG Γ Σ α β τ Hinv Hsub, !stateGS Σ, !schGS}
    {X R_s R_t : Type}
    (P Q : X → Any.t → iProp Σ) (arg : Any.t)
    fls flt Ist E g RR ps pt
    (ktr_s : unit → itree crisE R_s) (ktr_t : Any.t → itree crisE R_t)
    (msk_s msk_t : emask) (sp_s sp_t : specmap) :
  sp_s.1 !! fid SchHdr.yield = None →
  sp_t.1 !! fid SchHdr.yield = None →
  tame_update_msk msk_t →
  msk_t _ (subevent _ (Call SchHdr.yield.1 ()↑)) →
  Ist ∗
  (∃ n,
    AU <{ ∀∀ _ : unit, Ist, ∃∃ x, P x arg }>
      @ n, E, E, ∅
      <{ ∀∀ ret, Q x ret,
        COMM wsim fls flt Ist (E, E) g R_s R_t RR true true
          (⇓sbox(msk_s) (⇓smod(sp_s) 𝒴) >>= ktr_s)
          (⇓sbox(msk_t) (⇓smod(sp_t) 𝒴);;;
           x <- ⇓sbox(msk_t) (⇓smod(sp_t) (Ret ret));;
           ktr_t x) }>)%I ⊢
  wsim fls flt Ist (E, E) g R_s R_t RR ps pt
    (⇓sbox(msk_s) (⇓smod(sp_s) 𝒴) >>= ktr_s)
    (⇓sbox(msk_t) (⇓smod(sp_t) (tame_update P Q arg)) >>= ktr_t).
Proof.
  iIntros (HyS HyT Hmsk HyTcall) "[IST [%n AU]]".
  destruct Hmsk as [Hchoose [HassumeRes Hguarantee]].
  rewrite /tame_update.
  iApply wsim_reset. cCoind CIH g' Hg' with n.
  iIntros "[IST AU]".
  rewrite unfold_yield_iter.
  cStepsT.
  iApply wsim_yield_tgt_rr; [done|done|done|].
  iSplitL "IST"; first iFrame.
  iIntros "IST".
  cStepsT.
  iMod "AU" as "AU".
  iMod ("AU" $! tt with "IST") as (x) "[HP AU]".
  destruct _q.
  - cStepsT.
    iMod ("GRT" $! x with "HP") as "[Hres HP]".
    cForceT. iFrame "Hres".
    cStepsT.
    iMod ("AU" with "HP") as "[IST AU]".
    replace_t; cycle 1.
    { cByCoind CIH. iFrame. }
    symmetry; hnorm_itr.
  - cStepsT.
    iMod ("GRT" $! x with "HP") as "[Hres HQ]".
    cForceT. iFrame "Hres".
    cStepsT.
    iMod ("AU" with "HQ") as "[% [_ >AU]]".
    iApply wsim_mono_knowledge; last first.
    { iApply "AU". }
    { iIntros (???????) "?"; iApply Hg'; done. }
Qed.

(* Target-side tame update when the source yield is interpreted by the
   scheduler specification.  [Tid] is preserved across retries and returned
   to the commit continuation. *)
Lemma tame_update_tgt_ir
    `{!crisG Γ Σ α β τ Hinv Hsub, !stateGS Σ, !schGS}
    {X R_s R_t : Type}
    (P Q : X → Any.t → iProp Σ) (arg : Any.t)
    fls flt Ist E g RR ps pt (mtid stid : nat)
    (ktr_s : unit → itree crisE R_s) (ktr_t : Any.t → itree crisE R_t)
    (msk_s msk_t : emask) (sp_s sp_t : specmap) :
  sp_s.1 !! fid SchHdr.yield = fsp_some (SchA.yield_spec E) →
  sp_t.1 !! fid SchHdr.yield = None →
  tame_update_msk msk_t →
  msk_t _ (subevent _ (Call SchHdr.yield.1 ()↑)) →
  Ist ∗ Tid mtid stid ∗
  (∃ n,
    AU <{ ∀∀ _ : unit, Ist, ∃∃ x, P x arg }>
      @ n, E, E, ∅
      <{ ∀∀ ret, Q x ret,
        COMM Tid mtid stid -∗
          wsim fls flt Ist (E, E) g R_s R_t RR true true
            (⇓sbox(msk_s) (⇓smod(sp_s) 𝒴) >>= ktr_s)
            (⇓sbox(msk_t) (⇓smod(sp_t) 𝒴);;;
             x <- ⇓sbox(msk_t) (⇓smod(sp_t) (Ret ret));;
             ktr_t x) }>)%I ⊢
  wsim fls flt Ist (E, E) g R_s R_t RR ps pt
    (⇓sbox(msk_s) (⇓smod(sp_s) 𝒴) >>= ktr_s)
    (⇓sbox(msk_t) (⇓smod(sp_t) (tame_update P Q arg)) >>= ktr_t).
Proof.
  iIntros (HyS HyT Hmsk HyTcall) "[IST [TID [%n AU]]]".
  destruct Hmsk as [Hchoose [HassumeRes Hguarantee]].
  rewrite /tame_update.
  iApply wsim_reset. cCoind CIH g' Hg' with n.
  iIntros "[IST [TID AU]]".
  rewrite unfold_yield_iter.
  cStepsT.
  iApply wsim_yield_tgt_ir; [done|done|done|].
  iFrame "IST TID".
  iIntros "IST TID".
  cStepsT.
  iMod "AU" as "AU".
  iMod ("AU" $! tt with "IST") as (x) "[HP AU]".
  destruct _q.
  - cStepsT.
    iMod ("GRT" $! x with "HP") as "[Hres HP]".
    cForceT. iFrame "Hres".
    cStepsT.
    iMod ("AU" with "HP") as "[IST AU]".
    replace_t; cycle 1.
    { cByCoind CIH. iFrame. }
    symmetry; hnorm_itr.
  - cStepsT.
    iMod ("GRT" $! x with "HP") as "[Hres HQ]".
    cForceT. iFrame "Hres".
    cStepsT.
    iMod ("AU" with "HQ") as "[% [_ >AU]]".
    iApply wsim_mono_knowledge; last first.
    { iApply ("AU" with "TID"). }
    { iIntros (???????) "?"; iApply Hg'; done. }
Qed.

Lemma tame_update_acc_hide_ist
    {Γ : HRA} {Σ : GRA} {α : GAT.t} {β : GATIntp.t}
    {Hsub : subG Γ Σ} {Hinv : invGS Γ Σ α}
    {X_s X_t : Type}
    (Ist : X_s → iProp Σ)
    (αP_t : X_t → iProp Σ) (Pas : iProp Σ)
    (αQ_t : X_t → Any.t → iProp Σ)
    (αQ_s : X_s → Any.t → iProp Σ)
    (Q : X_s → X_t → Any.t → Any.t → iProp Σ)
    (HαQ_s : ∀ st ret_s, emp ⊢ αQ_s st ret_s)
    n Ew Eo Ei :
  @atomic_acc Γ Σ α β Hsub Hinv unit X_t n Ew Eo Ei
    (λ _ : unit, emp)%I αP_t Pas αQ_t
    (λ _ _, emp)%I
    (λ _ x_t ret_s ret_t, ∀ st, Ist st -∗ Q st x_t ret_s ret_t) ⊢
  @atomic_acc Γ Σ α β Hsub Hinv X_s X_t n Ew Eo Ei
    Ist αP_t Pas αQ_t αQ_s Q.
Proof.
  rewrite /atomic_acc.
  iIntros "Hacc". iMod "Hacc" as "Hacc". iModIntro.
  iIntros (st) "IST".
  iMod ("Hacc" $! tt with "[]") as (x_t) "[HP Hclose]"; first done.
  iExists x_t. iFrame "HP". iModIntro. iSplit.
  - iIntros "HP".
    iMod ("Hclose" with "HP") as "[_ HPas]".
    iModIntro. iFrame.
  - iIntros (ret_t) "HQ".
    iMod ("Hclose" with "HQ") as (ret_s) "[_ Hcont]".
    iExists ret_s. iModIntro. iSplitL "".
    { iApply HαQ_s. done. }
    iMod "Hcont" as "Hcont".
    iApply ("Hcont" with "IST").
Qed.

Local Lemma tac_tame_update_acc_hide_ist
    {Γ : HRA} {Σ : GRA} {α : GAT.t} {β : GATIntp.t}
    {Hsub : subG Γ Σ} {Hinv : invGS Γ Σ α}
    {X_s X_t : Type}
    (Γp Γs : environments.env (iProp Σ)) (i : positive)
    (Ist : X_s → iProp Σ)
    (αP_t : X_t → iProp Σ) (Pas : iProp Σ)
    (αQ_t : X_t → Any.t → iProp Σ)
    (αQ_s : X_s → Any.t → iProp Σ)
    (Q : X_s → X_t → Any.t → Any.t → iProp Σ)
    (HαQ_s : ∀ st ret_s, emp ⊢ αQ_s st ret_s)
    n Ew Eo Ei :
  environments.envs_entails (environments.Envs Γp Γs i)
    (@atomic_acc Γ Σ α β Hsub Hinv unit X_t n Ew Eo Ei
      (λ _ : unit, emp)%I αP_t Pas αQ_t
      (λ _ _, emp)%I
      (λ _ x_t ret_s ret_t,
        (∀ st, Ist st -∗ Q st x_t ret_s ret_t)%I)) →
  environments.envs_entails (environments.Envs Γp Γs i)
    (@atomic_acc Γ Σ α β Hsub Hinv X_s X_t n Ew Eo Ei
      Ist αP_t Pas αQ_t αQ_s Q).
Proof.
  rewrite !environments.envs_entails_unseal.
  iIntros (H).
  etrans; first exact H.
  apply tame_update_acc_hide_ist.
  exact HαQ_s.
Qed.

(* Access a fixed invariant assertion. Any ghost-state parameters are already
   applied in [Ist]; [X_a] indexes the resources exposed by the accessor. *)
Class IstInvAccess {Σ : GRA}
    {X_a : Type} (Pinv Ist : iProp Σ)
    (Pout Pclose : X_a → iProp Σ) := {
  ist_inv_acc :
    Pinv -∗ Ist -∗ ∃ x, Pout x ∗ (Pclose x -∗ Ist)
}.

Global Instance elim_inv_ist_aacc
    `{!crisG Γ Σ α β τ Hinv Hsub}
    {X_s X_t X_a : Type} (Pinv Ist : iProp Σ)
    (Pout Pclose : X_a → iProp Σ) `{!Persistent Pinv}
    `{!IstInvAccess Pinv Ist Pout Pclose}
    (n : nat) (Ew Eo Ei : coPset)
    (αP_t : X_t → iProp Σ) (Pas : iProp Σ)
    (αQ_t : X_t → Any.t → iProp Σ)
    (αQ_s : X_s → Any.t → iProp Σ)
    (Q : X_s → X_t → Any.t → Any.t → iProp Σ) :
  ElimInv
    (X:=(X_s * X_a)%type)
    (Ei ⊆ Eo) Pinv True (λ '(_, x), Pout x)
    (Some (λ '(_, x), (Pclose x -∗ Ist)%I))
    (atomic_acc n Ew Eo Ei
      (λ _ : X_s, Ist) αP_t Pas αQ_t αQ_s Q)
    (λ '(st, _),
      (∃ x_t, αP_t x_t ∗
        ((αP_t x_t =|n, Ew|={Eo}=∗ Ist ∗ Pas) ∧
         (∀ ret_t, αQ_t x_t ret_t o==∗
           ∃ ret_s, αQ_s st ret_s ∗
             =|n, Ew|={Eo}=> Q st x_t ret_s ret_t)))%I) | 0.
Proof.
  rewrite /ElimInv.
  iIntros (HEi) "(#Hinv & _ & Hcont)".
  iApply aacc_intro; first exact HEi.
  iIntros (st) "IST". iModIntro.
  iPoseProof (ist_inv_acc
    (Pinv:=Pinv) (Ist:=Ist) (Pout:=Pout) (Pclose:=Pclose)
    with "Hinv IST")
    as (x) "[HP Hclose]".
  iApply ("Hcont" $! (st, x)). iFrame.
Qed.

(* [iInv] on the simplified goal exposes only the invariant witness. The
   existing relational instance above remains available for direct AU users. *)
Global Instance elim_inv_ist_aacc_simple
    `{!crisG Γ Σ α β τ Hinv Hsub}
    {X_t X_a : Type} (Pinv Ist : iProp Σ)
    (Pout Pclose : X_a → iProp Σ) `{!Persistent Pinv}
    `{!IstInvAccess Pinv Ist Pout Pclose}
    (n : nat) (Ew Eo Ei : coPset)
    (P : X_t → iProp Σ) (B : iProp Σ)
    (Q K : X_t → Any.t → iProp Σ) :
  ElimInv (X:=X_a)
    (Ei ⊆ Eo) Pinv True Pout
    (Some (λ a, (Pclose a -∗ Ist)%I))
    (atomic_acc_simple n Ew Eo Ei Ist P B Q K)
    (λ _, (∃ x, P x ∗
      ((P x =|n, Ew|={Eo}=∗ Ist ∗ B) ∧
       (∀ ret, Q x ret o==∗ =|n, Ew|={Eo}=> K x ret)))%I) | 0.
Proof.
  rewrite /ElimInv -atomic_acc_equiv_simple.
  iIntros (HEi) "(#Hinv & _ & Hcont)".
  iApply aacc_intro; first exact HEi.
  iIntros ([]) "IST". iModIntro.
  iPoseProof (ist_inv_acc
    (Pinv:=Pinv) (Ist:=Ist) (Pout:=Pout) (Pclose:=Pclose)
    with "Hinv IST") as (a) "[Ha HcloseIST]".
  iDestruct ("Hcont" $! a with "[$]") as (x) "[HP Hclose]".
  iExists x. iFrame "HP". iSplit.
  - iIntros "HP". iApply "Hclose". done.
  - iIntros (ret) "HQ". iMod ("Hclose" with "HQ") as "HK".
    iModIntro. iExists (tt↑). iFrame.
Qed.

(* [tAaccIntro] retains [Ist] internally on abort and supplies it to the
   commit continuation. Reuse [aacc_intro] for the mask transition. *)
Local Lemma tac_tame_update_acc_intro_simple
    `{!crisG Γ Σ α β τ Hinv Hsub} {X : Type}
    n Ew Eo Ei (Ist B : iProp Σ) (P : X → iProp Σ)
    (Q K : X → Any.t → iProp Σ) :
  Ei ⊆ Eo →
  (∃ x, P x ∗
    ((P x =|n, Ew|={Eo}=∗ B) ∧
     (∀ ret, Q x ret o==∗ =|n, Ew|={Eo}=> (Ist -∗ K x ret)))) ⊢
  atomic_acc_simple n Ew Eo Ei Ist P B Q K.
Proof.
  intros HEi. rewrite -atomic_acc_equiv_simple.
  iIntros "Hcont". iApply aacc_intro; first exact HEi.
  iIntros ([]) "IST !>".
  iDestruct "Hcont" as (x) "[HP Hclose]".
  iExists x. iFrame "HP". iSplit.
  - iIntros "HP". iMod ("Hclose" with "HP") as "HB".
    iModIntro. iFrame.
  - iIntros (ret) "HQ". iMod ("Hclose" with "HQ") as "HK".
    iModIntro. iExists (tt↑). iSplit; first done.
    iMod "HK". iModIntro. iApply ("HK" with "IST").
Qed.

(* Open a target [tame_update], capturing the remaining spatial context in
   the atomic accessor's abort condition. *)
Local Ltac tApplyTameUpdate :=
  iApply tame_update_tgt;
  [ by simpl_sp
  | by simpl_sp
  | solve_msk
  | solve_msk
  | iFrame; iExists 0; iAuIntro; rewrite atomic_acc_equiv_simple
  ].

(* [TameAtomicProph] fills this hook after importing this file. *)
Ltac tForceTProphUpdate strict hd :=
  lazymatch strict with
  | true => fail 1 "tForceT: target head is not a supported tame update"
  | false => idtac
  end.

Local Ltac tForceTFallback strict msg :=
  lazymatch strict with
  | true => fail 1 msg
  | false => idtac
  end.

Local Ltac tForceTUpdate strict :=
  cNormS; cNormT;
  lazymatch goal with
  | |- environments.envs_entails _ (
      wsim _ _ _ _ _ _ _ _ _ _
        _ ?itt) =>
      lazymatch itt with
      | (⇓sbox(?msk) (⇓smod(?sp) ?body) >>= ?ktr) =>
          let hd := get_head body in
          lazymatch hd with
          | @tame_update => tApplyTameUpdate
          | _ => tForceTProphUpdate strict hd
          end
      | _ => tForceTFallback strict "tForceT: unsupported target computation"
      end
  | _ => tForceTFallback strict "tForceT: unsupported simulation goal"
  end.

(* Open either a bare target [tame_update] or a target [tame_triple].
   The latter exposes its body residual so the caller can discharge the outer
   postcondition after the body's closing yield. The public-return Choose
   stays pending until the body finishes. If the body starts with a supported
   tame update, open its atomic accessor as well. *)
Tactic Notation "tForceT" :=
  tForceTUpdate true.

Tactic Notation "tForceT" constr(x) "as" constr(HR) :=
  cNormS; cNormT;
  iApply (tame_triple_tgt _ _ _ _ x);
  [ idtac
  | iIntros (?) HR;
    tForceTUpdate false
  ].

(* Introduce a target tame-update accessor without exposing its simulation
   index.  The accessor retains [Ist] across aborts and returns it only to the
   commit continuation. *)
Tactic Notation "tAaccIntro" :=
  iStartProof;
  lazymatch goal with
  | |- environments.envs_entails _ (atomic_acc_simple _ _ _ _ _ _ _ _ _) =>
      iApply tac_tame_update_acc_intro_simple; first try solve_ndisj
  | |- environments.envs_entails (environments.Envs ?Γp ?Γs ?i)
      (@atomic_acc ?Γ ?Σ ?α ?β ?Hsub ?Hinv
        ?X_s ?X_t ?n ?Ew ?Eo ?Ei
        ?Ist ?αP_t ?Pas ?αQ_t ?αQ_s ?Q) =>
      notypeclasses refine (@tac_tame_update_acc_hide_ist
        Γ Σ α β Hsub Hinv X_s X_t
        Γp Γs i Ist αP_t Pas αQ_t αQ_s Q _ n Ew Eo Ei _);
      [ intros ? ?;
        first [done | fail "tAaccIntro: source post is not discharged by emp"]
      | iAaccIntro with ""
      ]
  | _ => fail "tAaccIntro: goal is not a target tame-update accessor"
  end.
