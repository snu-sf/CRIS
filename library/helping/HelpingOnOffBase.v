From CRIS.common Require Import CRIS.
From CRIS.modules Require Import LMod SMod.
From CRIS.simulations.gsim Require Import
  GSim GSimAdequacy GSimTactics GSimAux GSimMod.
From CRIS.filter Require Import CallFilter.
From CRIS.scheduler Require Import SchHeader SchI SchA.
From CRIS.helping Require Export HelpingOn HelpingOff HelpingAux.
From CRIS.helping Require Import HelpingOnOffAux HelpingOnOffResource.

Ltac unfold_trans :=
  rewrite /ModTr.trans_fnsem /SB.sandbox_body
    /ModTr.trans /SModTr.trans_fnsem /SModTr.trans /=.

Section HelpingOnOff.
  Import HelpingOn.
  Context `{!crisG Γ Σ α β τ _S _I, !schGS, !helpingGS}.
  (* sp, module name for the helping module *)
  Context (mn : string) (msk : gset string).
  Context (jobs : SAny.t → itree crisE (SAny.t + SAny.t)).

  Local Notation mod_src := (HelpingOff.t mn jobs ★ CFilter.filter msk SchI.t).
  Local Notation mod_tgt := (HelpingOn.t mn jobs ★ CFilter.filter msk SchI.t).

  Lemma helping_onoff_wf_src ctx :
    Mod.wf (mod_tgt ★ ctx) → Mod.wf (mod_src ★ ctx).
  Proof using.
    (* wf proof *)
    intros WF; ss.
    pose proof WF as WF1; eapply Mod.add_wf_inv in WF1 as [[? [? ?]]%Mod.add_wf_inv [? [Hdom Hnd]]].
    apply Mod.add_wf; eauto.
    { apply Mod.add_wf; eauto.
      { econs; ss; [mod_tac|prove_nodup]. }
      { rewrite /Mod.fnsems /HelpingOff.fnsems /= ?fmap_insert fmap_empty. set_solver. }
      { rewrite NoDup_app in Hnd; des; ss. }
    }
    { clear -Hdom.
      intros ? a ?; eapply Hdom; [|done]; move: a.
      rewrite ?dom_union_with /=. set_solver.
    }
  Qed.

  Definition msk_ctx (msk : emask) : Prop :=
    (∀ k, msk _ (subevent _ (SGet k)) = true → scope k ∉ SchI.scopes ++ HelpingOn.scopes mn) ∧
    (∀ k v, msk _ (subevent _ (SPut k v)) = true → scope k ∉ SchI.scopes ++ HelpingOn.scopes mn).

  Notation prog_s ctx rs := (LMod.prog
    (Mod.to_lmod
      ((SMod.to_mod ∅ (HelpingOff.Mod mn jobs)
      ★ CFilter.filter msk (SMod.to_mod ∅ SchI.smod)) ★ ctx) rs)).
  Notation prog_t ctx rs := (LMod.prog
    (Mod.to_lmod
      ((SMod.to_mod ∅ (HelpingOn.Mod mn jobs)
      ★ CFilter.filter msk (SMod.to_mod ∅ SchI.smod)) ★ ctx) rs)).

  Definition run_s : Any.t → itree (lmodE Σ) Any.t := λ x,
    ⇓cris (⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
      ((tau;; ⇓smod(∅) (HelpingOff.run jobs x)))).
  Definition run_t : Any.t → itree (lmodE Σ) Any.t := λ x,
    ⇓cris (⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
      ((tau;; ⇓smod(∅) (HelpingOn.run mn jobs x)))).

  Definition help_s : Any.t → itree (lmodE Σ) Any.t := λ x,
    ⇓cris (⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
      ((tau;; ⇓smod(∅) (HelpingOff.help x)))).
  Definition help_t : Any.t → itree (lmodE Σ) Any.t := λ x,
    ⇓cris (⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
      ((tau;; ⇓smod(∅) (HelpingOn.help mn jobs x)))).

  Definition yield : Any.t → itree (lmodE Σ) Any.t := λ x,
    ⇓cris (⇓sb(CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)))
      (tau;; ⇓smod(∅) (cfunU SchHdr.yield SchI.yield x))).
  Definition inner_spawn : Any.t → itree (lmodE Σ) Any.t := λ x,
    ⇓cris (⇓sb(CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)))
      (tau;; ⇓smod(∅) (cfunU SchHdr._spawn SchI.inner_spawn x))).
  Definition spawn : Any.t → itree (lmodE Σ) Any.t := λ x,
    ⇓cris (⇓sb(CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)))
      (tau;; ⇓smod(∅) (cfunU SchHdr.spawn SchI.spawn x))).
  Definition join : Any.t → itree (lmodE Σ) Any.t := λ x,
    ⇓cris (⇓sb(CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)))
      (tau;; ⇓smod(∅) (cfunU SchHdr.join SchI.join x))).

  Local Lemma dom_helping_on :
    dom (Mod.fnsems (HelpingOn.t mn jobs)) = set_map funid (Helping.exports mn).
  Proof. set_solver. Qed.

  Local Lemma dom_helping_off :
    dom (Mod.fnsems (HelpingOff.t mn jobs)) = set_map funid (Helping.exports mn).
  Proof. set_solver. Qed.

  Lemma prog_s_run ctx rs :
    Mod.wf (mod_src ★ ctx) → prog_s ctx rs (Helping.run mn) = Some run_s.
  Proof. intros ?. rewrite /LMod.prog Mod.to_lmod_fnsems. simpl_map; ss. Qed.

  Lemma prog_t_run ctx rs :
    Mod.wf (mod_tgt ★ ctx) → prog_t ctx rs (Helping.run mn) = Some run_t.
  Proof. intros ?. rewrite /LMod.prog Mod.to_lmod_fnsems. simpl_map; ss. Qed.

  Lemma prog_s_help ctx rs :
    Mod.wf (mod_src ★ ctx) → prog_s ctx rs (Helping.help mn) = Some help_s.
  Proof. intros ?. rewrite /LMod.prog Mod.to_lmod_fnsems. simpl_map; ss. Qed.

  Lemma prog_t_help ctx rs :
    Mod.wf (mod_tgt ★ ctx) → prog_t ctx rs (Helping.help mn) = Some help_t.
  Proof. intros ?. rewrite /LMod.prog Mod.to_lmod_fnsems. simpl_map; ss. Qed.

  Lemma prog_s_yield ctx rs :
    Mod.wf (mod_src ★ ctx) → prog_s ctx rs SchHdr.yield.1 = Some yield.
  Proof. intros ?. rewrite /LMod.prog Mod.to_lmod_fnsems. simpl_map; ss. Qed.

  Lemma prog_t_yield ctx rs :
    Mod.wf (mod_tgt ★ ctx) → prog_t ctx rs SchHdr.yield.1 = Some yield.
  Proof. intros ?. rewrite /LMod.prog Mod.to_lmod_fnsems. simpl_map; ss. Qed.

  Lemma prog_s_inner_spawn ctx rs :
    Mod.wf (mod_src ★ ctx) → prog_s ctx rs SchHdr._spawn.1 = Some inner_spawn.
  Proof. intros ?. rewrite /LMod.prog Mod.to_lmod_fnsems. simpl_map; ss. Qed.

  Lemma prog_t_inner_spawn ctx rs :
    Mod.wf (mod_tgt ★ ctx) → prog_t ctx rs SchHdr._spawn.1 = Some inner_spawn.
  Proof. intros ?. rewrite /LMod.prog Mod.to_lmod_fnsems. simpl_map; ss. Qed.

  Lemma prog_s_spawn ctx rs :
    Mod.wf (mod_src ★ ctx) → prog_s ctx rs SchHdr.spawn.1 = Some spawn.
  Proof. intros ?. rewrite /LMod.prog Mod.to_lmod_fnsems. simpl_map; ss. Qed.

  Lemma prog_t_spawn ctx rs :
    Mod.wf (mod_tgt ★ ctx) → prog_t ctx rs SchHdr.spawn.1 = Some spawn.
  Proof. intros ?. rewrite /LMod.prog Mod.to_lmod_fnsems. simpl_map; ss. Qed.

  Lemma prog_s_join ctx rs :
    Mod.wf (mod_src ★ ctx) → prog_s ctx rs SchHdr.join.1 = Some join.
  Proof. intros ?. rewrite /LMod.prog Mod.to_lmod_fnsems. simpl_map; ss. Qed.

  Lemma prog_t_join ctx rs :
    Mod.wf (mod_tgt ★ ctx) → prog_t ctx rs SchHdr.join.1 = Some join.
  Proof. intros ?. rewrite /LMod.prog Mod.to_lmod_fnsems. simpl_map; ss. Qed.

  Lemma prog_s_prog_t fn ctx rs_s rs_t :
    Mod.wf ((HelpingOn.t mn jobs ★ CFilter.filter msk SchI.t) ★ ctx) →
    (prog_s ctx rs_s fn = None ∧ prog_t ctx rs_t fn = None) ∨
    ((fn = Helping.run mn ∧ prog_s ctx rs_s fn = Some run_s ∧
      prog_t ctx rs_t fn = Some run_t) ∨
    (fn = Helping.help mn ∧ prog_s ctx rs_s fn = Some help_s ∧
      prog_t ctx rs_t fn = Some help_t)) ∨
    (funid fn ∈ dom (Mod.fnsems SchI.t) ∧
      (∃ bd, prog_s ctx rs_s fn = Some (ModTr.trans_fnsem (SB.sandbox_body
        (CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)), bd)))) ∧
      prog_t ctx rs_t fn = prog_s ctx rs_s fn) ∨
    (funid fn ∈ dom (Mod.fnsems ctx) ∧
      prog_t ctx rs_t fn = prog_s ctx rs_s fn ∧
      (∃ msk bd,
        prog_s ctx rs_s fn =
          Some (ModTr.trans_fnsem (SB.sandbox_body (msk, bd))) ∧
        msk_ctx msk)).
  Proof using H.
    intros Hwf; pose proof Hwf as Hwf2; apply Mod.add_wf_inv in Hwf2 as [Hwfl [Hwfctx [Hdisj ?]]].
    pose proof Hwfl as Hwftgt; apply Mod.add_wf_inv in Hwfl as [Hwfhelp [Hwfsch [Hdisj2 ?]]].
    apply helping_onoff_wf_src in Hwf as Hwfsrc.
    destruct (decide (funid fn ∈ dom (Mod.fnsems (mod_tgt ★ ctx)))) as [Hfn|Hfn]; cycle 1.
    { left; split.
      { rewrite /LMod.prog Mod.to_lmod_fnsems not_elem_of_dom_1; first ss.
        revert Hfn; rewrite ?Mod.dom_fnsems_add dom_helping_off dom_helping_on //.
      }
      { rewrite /LMod.prog Mod.to_lmod_fnsems not_elem_of_dom_1; ss. }
    }
    right.
    rewrite ?Mod.dom_fnsems_add in Hfn; set_unfold in Hfn; destruct Hfn as [[Hfn|Hfn]|Hfn].
    { left; pose proof Hwfsrc as ?; apply Mod.add_wf_inv in Hwfsrc as [? [? ?]].
      des; clarify; [left|right]; split; auto; split;
        rewrite /LMod.prog Mod.to_lmod_fnsems; erewrite (lookup_fnsems_l); auto;
        try (erewrite lookup_fnsems_l; auto; s; rewrite /HelpingOff.fnsems /HelpingOn.fnsems;
          simpl_map; ss; fail); ss.
    }
    { pose proof Hwfsrc as ?; apply Mod.add_wf_inv in Hwfsrc as [? [? ?]].
      right; left; split; first by (des; clarify; set_solver).
      assert (Hfn2 : funid fn ∈ dom (Mod.fnsems (CFilter.filter msk SchI.t))).
      { des; clarify; set_solver. }
      clear Hfn.
      assert (Mod.fnsems ctx !! funid fn = None) by
        (rewrite not_elem_of_dom_1 //; intros ?; eapply Hdisj; eauto;
          rewrite Mod.dom_fnsems_add elem_of_union; right; done).
      assert (Mod.fnsems (HelpingOff.t mn jobs) !! funid fn = None).
      { rewrite not_elem_of_dom_1 //; intros ?; eapply Hdisj2; set_solver. }
      assert (Mod.fnsems (HelpingOn.t mn jobs) !! funid fn = None).
      { rewrite not_elem_of_dom_1 //; intros ?; eapply Hdisj2; eauto. }
      rewrite /LMod.prog ?Mod.to_lmod_fnsems !(lookup_fnsems_None_r _ ctx) //.
      rewrite ?(lookup_fnsems_None_l) //; split; [|refl].
      set_unfold in Hfn2; des; clarify; simpl_map; eauto.
    }
    { right; right; split; first done.
      apply elem_of_dom in Hfn as [[[msk' bd]|] Hfn]; cycle 1.
      { exfalso; inv Hwfctx; rewrite map_Forall_lookup in wf_fns;
          hexploit (wf_fns (funid fn) None); auto; by (intros []).
      }
      rewrite /LMod.prog ?Mod.to_lmod_fnsems; try repeat erewrite lookup_fnsems_r; eauto.
      esplits; eauto.
      eapply Mod.add_wf_inv in Hwf as [? [? [? [? [Hnd ?]]%NoDup_app]]].
      hexploit (Mod.well_scoped_fns ctx); rewrite map_Forall_lookup => /(_ (funid fn) (msk', bd)).
      rewrite lookup_omap Hfn => /(_ eq_refl) [Hput Hget]; split.
      { intros ? ?%Hget; rewrite elem_of_app; ss; ii; exfalso; eapply Hnd; eauto.
        rewrite sorting.merge_sort_Permutation; rewrite elem_of_cons; des; [right|left]; set_solver.
      }
      { intros ? ? ?%Hput; rewrite elem_of_app; ss; ii; exfalso; eapply Hnd; eauto.
        rewrite sorting.merge_sort_Permutation; rewrite elem_of_cons; des; [right|left]; set_solver.
      }
    }
  Qed.

  Definition help_payload : Type := (nat * SAny.t * option namespace)%type.
  Definition client_roles : Type :=
    (option help_payload * option help_payload)%type.
  Inductive owner_phase :=
	  | OwnerActive
	  | OwnerPrehelp
	  | OwnerPrehelpResume.
  Inductive thread_role :=
  | ThreadOwner
      (phase : owner_phase) (owner : nat * help_state * client_roles)
  | ThreadHelper (helper : nat * (SAny.t * option namespace)).

	  Definition thread_role_wf current
	      (ths : list (nat * option SAny.t)) i (role : option thread_role) : Prop :=
	    match role with
	    | Some (ThreadOwner OwnerPrehelp _) =>
	        i = current ∧ True
	    | Some (ThreadOwner _ (_, Pend _ _, _))
	    | Some (ThreadOwner _ (_, InProgress, (Some _, _))) =>
	        ∃ mtid_i ro_i, ths !! mtid_i = Some (i, ro_i)
    | _ => True
    end.

  Lemma thread_role_wf_switch current current' ths i role :
    i ≠ current →
    thread_role_wf current ths i role →
    thread_role_wf current' ths i role.
	  Proof.
	    intros Hneq Hwf.
	    destruct role as [[phase [[rid st] roles]|helper]|]; simpl in *; auto.
	    destruct phase; simpl in *; auto.
	    destruct Hwf as [Heq _]. exfalso. apply Hneq, Heq.
  Qed.

  Lemma thread_role_wf_app current ths ths' i role :
    thread_role_wf current ths i role →
    thread_role_wf current (ths ++ ths') i role.
  Proof.
    intros Hwf.
    destruct role as [[phase [[rid st] [incoming outgoing]]|helper]|];
      simpl in *; auto.
    destruct phase; simpl in *; auto.
    all: destruct st; simpl in *; auto.
    all: try destruct incoming; simpl in *; auto.
    all: destruct Hwf as [mtid_i [ro_i Hlookup]];
      exists mtid_i, ro_i; rewrite lookup_app_l;
      [exact Hlookup|eapply lookup_lt_Some; eauto].
  Qed.

  Lemma thread_role_wf_update_result
      current ths i role mtid st ro ro' :
    ths !! mtid = Some (st, ro) →
    thread_role_wf current ths i role →
    thread_role_wf current (<[mtid := (st, ro')]> ths) i role.
  Proof.
    intros Hentry Hwf.
    destruct role as [[phase [[rid hst] [incoming outgoing]]|helper]|];
      simpl in *; auto.
    destruct phase; simpl in *; auto.
    all: destruct hst; simpl in *; auto.
    all: try destruct incoming; simpl in *; auto.
    all: destruct Hwf as [mtid_i [ro_i Hlookup]];
      destruct (decide (mtid_i = mtid)) as [->|Hne].
    all: try (rewrite Hentry in Hlookup; injection Hlookup as <- <-;
      exists mtid, ro'; rewrite list_lookup_insert;
      [done|eapply lookup_lt_Some; eauto]).
    all: exists mtid_i, ro_i; rewrite list_lookup_insert_ne //.
  Qed.

  Lemma thread_role_wf_owner_prehelp_nonpending
      current ths i rid st roles :
    thread_role_wf current ths i
      (Some (ThreadOwner OwnerPrehelp (rid, st, roles))) →
    (∀ arg, st ≠ Pend None arg) →
    i = current ∧ True.
	  Proof.
	    intros Hwf _. exact Hwf.
  Qed.

  Lemma thread_role_wf_owner_resume_to_prehelp
      current ths i rid st roles :
    thread_role_wf current ths i
      (Some (ThreadOwner OwnerPrehelpResume (rid, st, roles))) →
    (∀ arg, st ≠ Pend None arg) →
    i = current →
    thread_role_wf current ths i
      (Some (ThreadOwner OwnerPrehelp (rid, st, roles))).
	  Proof.
	    intros _ _ ->. done.
  Qed.

  Lemma thread_role_wf_owner_prehelp_not_pend
	      current ths i rid st roles :
	    thread_role_wf current ths i
	      (Some (ThreadOwner OwnerPrehelp (rid, st, roles))) →
	    (∀ arg, st ≠ Pend None arg) →
	    ∀ arg, st ≠ Pend None arg.
	  Proof.
    intros _ Hnone. exact Hnone.
  Qed.

  Lemma thread_role_wf_owner_done_nonprehelp
      current ths i phase rid ret outgoing :
    phase ≠ OwnerPrehelp →
    thread_role_wf current ths i
      (Some (ThreadOwner phase (rid, Done ret, (None, outgoing)))).
  Proof.
    intros Hphase. destruct phase; simpl; auto. contradiction.
  Qed.

  Definition requests
      (tl : list (itree (lmodE Σ) Any.t * itree (lmodE Σ) Any.t *
        option thread_role))
      : list nat :=
    foldr
      (λ '(itrs, e) acc,
        match e with
        | Some (ThreadOwner _ (req, _, _)) => req :: acc
        | _ => acc
        end)
      [] tl.

  Lemma requests_app l1 l2 : requests (l1 ++ l2) = requests l1 ++ requests l2.
  Proof. induction l1; ss; repeat case_match; ss; rewrite IHl1 //. Qed.

  Lemma requests_in rid l :
    rid ∈ requests l →
    ∃ stid phase st no,
      l.*2 !! stid = Some (Some (ThreadOwner phase (rid, st, no))).
  Proof.
    induction l as [|entry l IHl]; first (intros; set_solver).
    destruct entry as [[itr_s itr_t] role].
    destruct role as [[phase [[rid2 st] roles]|helper]|]; simpl.
    - intros [->|[stid Hstid]%IHl]%elem_of_cons.
      + exists 0, phase, st, roles. reflexivity.
      + exists (S stid). eauto.
    - intros [stid Hstid]%IHl. exists (S stid). eauto.
    - intros [stid Hstid]%IHl. exists (S stid). eauto.
  Qed.

  Lemma requests_inr stid es0 es1 arg tl :
    (tl !! stid = Some (es0, None) ∨
      ∃ arg0, tl !! stid = Some (es0, Some (ThreadHelper arg0))) →
    requests (<[stid := (es1, Some (ThreadHelper arg))]> tl) = requests tl.
  Proof.
    intros [[tl1 [tl2 [-> ->]]]%elem_of_list_split_length|
      [? [tl1 [tl2 [-> ->]]]%elem_of_list_split_length]];
      rewrite insert_app_r_alt // Nat.sub_diag /= ?requests_app //=.
  Qed.

  Lemma requests_owner_update
      tl stid es0 es1 phase0 phase1 rid st0 st1 roles0 roles1 :
    tl !! stid =
      Some (es0, Some (ThreadOwner phase0 (rid, st0, roles0))) →
    requests
      (<[stid := (es1,
        Some (ThreadOwner phase1 (rid, st1, roles1)))]> tl) =
      requests tl.
  Proof using.
    intros [tl1 [tl2 [-> ->]]]%elem_of_list_split_length.
    rewrite insert_app_r_alt // Nat.sub_diag !requests_app //=.
  Qed.

  Lemma requests_id stid es1 tl :
    NoDup (requests tl) → NoDup (requests (<[stid:=(es1, None)]> tl)).
  Proof.
    destruct (decide (stid < length tl)) as [Hstid|]; cycle 1.
    { rewrite list_insert_ge //; lia. }
    apply lookup_lt_is_Some_2 in Hstid as [e Hstid]; apply elem_of_list_split_length in Hstid.
    destruct Hstid as [tl1 [tl2 [-> ->]]].
    rewrite insert_app_r_alt // Nat.sub_diag /= !requests_app /=; repeat case_match; ss.
    rewrite cons_app Permutation_app_swap_app NoDup_cons; i; des; ss.
  Qed.

  Lemma requests_fmap_snd tl tl2 :
    tl.*2 = tl2.*2 →
    requests tl = requests tl2.
  Proof.
    revert tl2; induction tl as [|[p e] tl]; intros [|[p2 e2] tl2]; try done.
    rewrite !fmap_cons (cons_app (p, e)) (cons_app (p2, e2)) !requests_app.
    intros Heq; inv Heq; rewrite (IHtl tl2); ss.
  Qed.

  Definition role_owner (role : option thread_role) :
      option (nat * help_state * client_roles) :=
    match role with
    | Some (ThreadOwner _ owner) => Some owner
    | _ => None
    end.

  Definition role_helper (role : option thread_role) :
      option (nat * (SAny.t * option namespace)) :=
    match role with
    | Some (ThreadHelper helper) => Some helper
    | Some (ThreadOwner _ (_, _, (_, Some (rid, arg, N)))) =>
        Some (rid, (arg, N))
    | _ => None
    end.

  Definition owner_at
      (tl : list (itree (lmodE Σ) Any.t * itree (lmodE Σ) Any.t * option thread_role))
      (stid : nat) : option (nat * help_state * client_roles) :=
    match tl.*2 !! stid with
    | Some role => role_owner role
    | _ => None
    end.

  Definition helper_at
      (tl : list (itree (lmodE Σ) Any.t * itree (lmodE Σ) Any.t * option thread_role))
      (stid : nat) : option (nat * (SAny.t * option namespace)) :=
    match tl.*2 !! stid with
    | Some role => role_helper role
    | _ => None
    end.

  Lemma owner_at_lookup tl stid es role :
    tl !! stid = Some (es, role) → owner_at tl stid = role_owner role.
  Proof. intros Hlookup. rewrite /owner_at list_lookup_fmap Hlookup //. Qed.

  Lemma helper_at_lookup tl stid es role :
    tl !! stid = Some (es, role) → helper_at tl stid = role_helper role.
  Proof. intros Hlookup. rewrite /helper_at list_lookup_fmap Hlookup //. Qed.

  Lemma owner_at_Some_inv tl stid owner :
    owner_at tl stid = Some owner →
    ∃ es phase, tl !! stid = Some (es, Some (ThreadOwner phase owner)).
  Proof.
    rewrite /owner_at. destruct (tl.*2 !! stid) as [role|] eqn:Hrole; last done.
    destruct role as [[phase owner'|helper]|]; cbn; try done.
    intros Heq; inv Heq.
    apply list_lookup_fmap_inv in Hrole as [[es role] [Hlookup Heq]].
    cbn in Hlookup. subst role. eauto.
  Qed.

  Lemma owner_at_insert_eq tl stid es role :
    stid < length tl →
    owner_at (<[stid := (es, role)]> tl) stid = role_owner role.
  Proof.
    intros Hlen. rewrite /owner_at list_lookup_fmap list_lookup_insert //= length_fmap //.
  Qed.

  Lemma helper_at_insert_eq tl stid es role :
    stid < length tl →
    helper_at (<[stid := (es, role)]> tl) stid = role_helper role.
  Proof.
    intros Hlen. rewrite /helper_at list_lookup_fmap list_lookup_insert //= length_fmap //.
  Qed.

  Lemma owner_at_insert_ne tl i j es role :
    i ≠ j → owner_at (<[i := (es, role)]> tl) j = owner_at tl j.
  Proof.
    intros Hne. rewrite /owner_at !list_lookup_fmap list_lookup_insert_ne //.
  Qed.

  Lemma helper_at_insert_ne tl i j es role :
    i ≠ j → helper_at (<[i := (es, role)]> tl) j = helper_at tl j.
  Proof.
    intros Hne. rewrite /helper_at !list_lookup_fmap list_lookup_insert_ne //.
  Qed.

  Lemma owner_at_append_none tl es stid :
    owner_at (tl ++ [(es, None)]) stid = owner_at tl stid.
  Proof.
    rewrite /owner_at fmap_app /=.
    destruct (decide (stid < length tl)) as [Hlt|Hge].
    { rewrite lookup_app_l; [done|rewrite length_fmap; done]. }
    rewrite lookup_app_r; [|rewrite length_fmap; lia].
    assert (Hnone : tl.*2 !! stid = None).
    { apply lookup_ge_None_2. rewrite length_fmap; lia. }
    rewrite Hnone.
    rewrite length_fmap. destruct (stid - length tl); done.
  Qed.

  Lemma helper_at_append_none tl es stid :
    helper_at (tl ++ [(es, None)]) stid = helper_at tl stid.
  Proof.
    rewrite /helper_at fmap_app /=.
    destruct (decide (stid < length tl)) as [Hlt|Hge].
    { rewrite lookup_app_l; [done|rewrite length_fmap; done]. }
    rewrite lookup_app_r; [|rewrite length_fmap; lia].
    assert (Hnone : tl.*2 !! stid = None).
    { apply lookup_ge_None_2. rewrite length_fmap; lia. }
    rewrite Hnone.
    rewrite length_fmap. destruct (stid - length tl); done.
  Qed.

  Definition reqmap_rel
      (tl : list (itree (lmodE Σ) Any.t * itree (lmodE Σ) Any.t *
        option thread_role))
      (reqmap : gmap nat help_state) : Prop :=
    NoDup (requests tl) ∧
    (∃ (f : nat → option nat),
      Inj (=) (λ x y, ∃ z, x = Some z ∧ y = Some z) f ∧
      (∀ stid, is_Some (f stid) ↔ is_Some (helper_at tl stid)) ∧
      (∀ stid stid2 reqid arg, f stid = Some stid2 →
        helper_at tl stid = Some (reqid, arg) →
        ∃ outgoing, owner_at tl stid2 = Some
          (reqid, InProgress, (Some (reqid, arg.1, arg.2), outgoing)))) ∧
    (∀ stid rid st roles,
      owner_at tl stid = Some (rid, st, roles) → reqmap !! rid = Some st) ∧
    (∀ rid N arg, reqmap !! rid = Some (Pend N arg) →
      ∃ stid incoming outgoing, owner_at tl stid =
        Some (rid, Pend N arg, (incoming, outgoing))).

  Lemma owner_at_fmap_snd tl tl' stid :
    tl.*2 = tl'.*2 → owner_at tl stid = owner_at tl' stid.
  Proof. intros Heq. rewrite /owner_at Heq //. Qed.

  Lemma helper_at_fmap_snd tl tl' stid :
    tl.*2 = tl'.*2 → helper_at tl stid = helper_at tl' stid.
  Proof. intros Heq. rewrite /helper_at Heq //. Qed.

  Lemma reqmap_rel_fmap_snd tl tl' reqmap :
    tl.*2 = tl'.*2 → reqmap_rel tl reqmap → reqmap_rel tl' reqmap.
  Proof using.
    intros Heq [Hnodup [[f [Hinj [Hf1 Hf2]]] [Hrel1 Hrel2]]].
    split.
    { rewrite -(requests_fmap_snd tl tl' Heq). exact Hnodup. }
    splits.
    { exists f; splits; first exact Hinj.
      { intros stid. rewrite -(helper_at_fmap_snd tl tl' stid Heq). apply Hf1. }
      intros stid stid2 reqid arg Hf Hhelper.
      rewrite -(helper_at_fmap_snd tl tl' stid Heq) in Hhelper.
      destruct (Hf2 stid stid2 reqid arg Hf Hhelper) as [outgoing Howner].
      exists outgoing. rewrite -(owner_at_fmap_snd tl tl' stid2 Heq). exact Howner.
    }
    { intros stid rid st roles Howner.
      apply (Hrel1 stid rid st roles).
      rewrite (owner_at_fmap_snd tl tl' stid Heq). exact Howner. }
    intros rid N arg Hreq.
    destruct (Hrel2 rid N arg Hreq) as [stid [incoming [outgoing Howner]]].
    exists stid, incoming, outgoing.
    rewrite -(owner_at_fmap_snd tl tl' stid Heq). exact Howner.
  Qed.

  Lemma reqmap_rel_id stid es0 es1 r tl reqmap :
    tl !! stid = Some (es0, r) →
    reqmap_rel tl reqmap →
    reqmap_rel (<[stid:=(es1, r)]> tl) reqmap.
  Proof using.
    intros Hin Hrel. eapply reqmap_rel_fmap_snd; last exact Hrel.
    apply elem_of_list_split_length in Hin as [tl1 [tl2 [-> ->]]].
    rewrite insert_app_r_alt // Nat.sub_diag !fmap_app //=.
  Qed.

  Lemma reqmap_rel_owner_phase
      tl reqmap stid es0 es1 phase0 phase1 owner :
    tl !! stid = Some (es0, Some (ThreadOwner phase0 owner)) →
    reqmap_rel tl reqmap →
    reqmap_rel
      (<[stid := (es1, Some (ThreadOwner phase1 owner))]> tl) reqmap.
  Proof using.
    intros Hin [Hnodup [[f [Hinj [Hf1 Hf2]]] [Hrel1 Hrel2]]].
    apply lookup_lt_Some in Hin as Hlen.
    pose proof (owner_at_lookup _ _ _ _ Hin) as Howner; cbn in Howner.
    pose proof (helper_at_lookup _ _ _ _ Hin) as Hhelper; cbn in Hhelper.
    assert (Hrequests :
      requests (<[stid := (es1, Some (ThreadOwner phase1 owner))]> tl) =
      requests tl).
    { revert Hin; intros [tl1 [tl2 [-> ->]]]%elem_of_list_split_length.
      rewrite insert_app_r_alt // Nat.sub_diag !requests_app //=. }
    assert (Howners : ∀ i,
      owner_at (<[stid := (es1, Some (ThreadOwner phase1 owner))]> tl) i =
      owner_at tl i).
    { intros i. destruct (decide (i = stid)) as [->|Hne].
      { rewrite owner_at_insert_eq // Howner //. }
      rewrite owner_at_insert_ne //. }
    assert (Hhelpers : ∀ i,
      helper_at (<[stid := (es1, Some (ThreadOwner phase1 owner))]> tl) i =
      helper_at tl i).
    { intros i. destruct (decide (i = stid)) as [->|Hne].
      { rewrite helper_at_insert_eq // Hhelper //. }
      rewrite helper_at_insert_ne //. }
    split; first by rewrite Hrequests.
    splits.
    { exists f; splits; first done.
      { intros i. rewrite Hf1 Hhelpers //. }
      intros i j reqid arg Hmap Hhelp.
      rewrite Hhelpers in Hhelp.
      destruct (Hf2 i j reqid arg Hmap Hhelp) as [outgoing HownerAt].
      exists outgoing. rewrite Howners. exact HownerAt. }
    { intros i rid st roles HownerAt.
      rewrite Howners in HownerAt. eapply Hrel1; exact HownerAt. }
    intros rid N arg Hreq.
    destruct (Hrel2 rid N arg Hreq) as [i [incoming [outgoing HownerAt]]].
    exists i, incoming, outgoing. rewrite Howners. exact HownerAt.
  Qed.

  Lemma reqmap_rel_id_2
      tl reqmap stid_helper stid_helpee rid arg arg2 helper1 helpee1
      phase outgoing :
    tl.*2 !! stid_helper = Some (Some (ThreadHelper (rid, arg))) →
    tl.*2 !! stid_helpee = Some (Some
      (ThreadOwner phase
        (rid, InProgress, (Some (rid, arg.1, arg.2), outgoing)))) →
    reqmap_rel tl reqmap →
    (∃ (f : nat → option nat),
      Inj (=) (λ x y, ∃ z, x = Some z ∧ y = Some z) f ∧
      (∀ stid, is_Some (f stid) ↔ is_Some (helper_at tl stid)) ∧
      (∀ stid stid2 reqid arg, f stid = Some stid2 →
        helper_at tl stid = Some (reqid, arg) →
        (∃ outgoing, owner_at tl stid2 = Some
          (reqid, InProgress, (Some (reqid, arg.1, arg.2), outgoing)))) ∧
      f stid_helper = Some stid_helpee) →
    reqmap_rel
      (<[stid_helper := (helper1, Some (ThreadHelper (rid, arg2)))]>
        (<[stid_helpee := (helpee1, Some
          (ThreadOwner phase
            (rid, InProgress,
              (Some (rid, arg2.1, arg2.2), outgoing))))]> tl))
      (<[rid := InProgress]> reqmap).
  Proof using H H0 _I _S crisG0 jobs mn msk Γ Σ α β τ.
    intros Hhelper Hhelpee [Hnodup [_ [Hrel1 Hrel2]]] [f [Hinj [Hf1 [Hf2 Hfstid]]]].
    apply list_lookup_fmap_Some in Hhelper as [[? o] [Hhelper ?]]; ss; subst o.
    apply list_lookup_fmap_Some in Hhelpee as [[? o] [Hhelpee ?]]; ss; subst o.
    pose proof (helper_at_lookup _ _ _ _ Hhelper) as HhelperAt; cbn in HhelperAt.
    pose proof (owner_at_lookup _ _ _ _ Hhelper) as HhelperOwnerAt;
      cbn in HhelperOwnerAt.
    pose proof (helper_at_lookup _ _ _ _ Hhelpee) as HhelpeeHelperAt;
      cbn in HhelpeeHelperAt.
    pose proof (owner_at_lookup _ _ _ _ Hhelpee) as HhelpeeAt; cbn in HhelpeeAt.
    apply lookup_lt_Some in Hhelper as Hhelperlen. apply lookup_lt_Some in Hhelpee as Hhelpeelen.
    assert (stid_helpee ≠ stid_helper) by
      (intros ->; rewrite Hhelper in Hhelpee; discriminate).
    split.
    { erewrite (requests_inr stid_helper); [|rewrite list_lookup_insert_ne //; right; eauto].
      revert Hhelpee; intros [tl1 [tl2 [-> ->]]]%elem_of_list_split_length.
      rewrite insert_app_r_alt // Nat.sub_diag /= requests_app /=.
      rewrite requests_app //= in Hnodup.
    }
    splits.
    { exists f; splits; first done.
      { intros stid; rewrite Hf1; destruct (decide (stid = stid_helper)) as [->|?].
        { rewrite HhelperAt helper_at_insert_eq ?length_insert //=. }
        rewrite helper_at_insert_ne; [|congruence].
        destruct (decide (stid = stid_helpee)) as [->|?].
        { rewrite HhelpeeHelperAt helper_at_insert_eq //=. }
        rewrite helper_at_insert_ne //.
      }
      intros stid stid2 reqid0 arg0 Hmap Hhelp.
      destruct (decide (stid = stid_helper)) as [->|Hstidhelper].
      { rewrite helper_at_insert_eq ?length_insert //= in Hhelp; clarify.
        exists outgoing.
        rewrite owner_at_insert_ne; [|congruence].
        rewrite owner_at_insert_eq //=.
      }
      rewrite helper_at_insert_ne in Hhelp; [|congruence].
      assert (Hhelp_old :
        helper_at tl stid = Some (reqid0, arg0)).
      { destruct (decide (stid = stid_helpee)) as [->|Hstidhelpee].
        { rewrite HhelpeeHelperAt.
          rewrite helper_at_insert_eq //= in Hhelp. }
        rewrite helper_at_insert_ne in Hhelp; [exact Hhelp|congruence]. }
      destruct (Hf2 stid stid2 reqid0 arg0 Hmap Hhelp_old)
        as [outgoing0 Howner].
      destruct (decide (stid2 = stid_helper)) as [->|Hstid2helper].
      { rewrite HhelperOwnerAt in Howner. discriminate. }
      destruct (decide (stid2 = stid_helpee)) as [->|Hstid2helpee].
      { exfalso. apply Hstidhelper. apply (Hinj stid stid_helper).
        exists stid_helpee. eauto. }
      exists outgoing0.
      rewrite owner_at_insert_ne; [|congruence].
      rewrite owner_at_insert_ne //.
    }
    { intros stid reqid0 st roles HownerNew.
      destruct (decide (stid_helper = stid)) as [->|Hhelperstid].
      { rewrite owner_at_insert_eq ?length_insert //= in HownerNew. }
      rewrite owner_at_insert_ne in HownerNew; [|exact Hhelperstid].
      destruct (decide (stid_helpee = stid)) as [->|Hhelpeestid].
      { rewrite owner_at_insert_eq //= in HownerNew; clarify.
        rewrite lookup_insert //. }
      rewrite owner_at_insert_ne in HownerNew; [|exact Hhelpeestid].
      rewrite lookup_insert_ne; [eapply Hrel1; exact HownerNew|].
      intros ->.
      destruct (owner_at_Some_inv _ _ _ HownerNew) as [es [phase' Hstid]].
      revert Hhelpee; intros [tl1 [tl2 [-> ->]]]%elem_of_list_split_length.
      rewrite requests_app /= cons_app Permutation_app_swap_app in Hnodup.
      apply NoDup_cons in Hnodup; apply Hnodup.
      apply lookup_app_Some in Hstid as [Hstid|[? Hstid]].
      { apply elem_of_app; left.
        apply elem_of_list_split_length in Hstid as [? [? [-> ->]]].
        rewrite requests_app /=; set_solver-.
      }
      assert (stid - length tl1 ≠ 0).
      { lia. }
      destruct (stid - length tl1) as [|k] eqn:Hidx; first contradiction.
      cbn in Hstid.
      apply elem_of_list_split_length in Hstid as [? [? [-> ->]]].
      apply elem_of_app; right.
      rewrite requests_app //=; set_solver-.
    }
    intros rid1 N1 arg1; destruct (decide (rid1 = rid)).
    { subst; rewrite lookup_insert; i; clarify. }
    rewrite lookup_insert_ne //; intros Hreq.
    destruct (Hrel2 rid1 N1 arg1 Hreq) as
      [stid1 [incoming [outgoing1 Howner]]].
    exists stid1, incoming, outgoing1.
    destruct (decide (stid_helper = stid1)) as [->|Hhelperstid1].
    { rewrite HhelperOwnerAt in Howner. discriminate. }
    rewrite owner_at_insert_ne; [|exact Hhelperstid1].
    destruct (decide (stid_helpee = stid1)) as [->|Hhelpeestid1].
    { rewrite HhelpeeAt in Howner. clarify. }
    rewrite owner_at_insert_ne //.
  Qed.

  Lemma reqmap_rel_inprogress_done
      tl reqmap stid_helper stid_helpee reqid arg ret helper1 helpee1
      phase outgoing :
    tl.*2 !! stid_helper = Some (Some (ThreadHelper (reqid, arg))) →
    tl.*2 !! stid_helpee = Some (Some
      (ThreadOwner phase
        (reqid, InProgress, (Some (reqid, arg.1, arg.2), outgoing)))) →
    reqmap_rel tl reqmap →
    (∃ (f : nat → option nat),
      Inj (=) (λ x y, ∃ z, x = Some z ∧ y = Some z) f ∧
      (∀ stid, is_Some (f stid) ↔ is_Some (helper_at tl stid)) ∧
      (∀ stid stid2 reqid arg, f stid = Some stid2 →
        helper_at tl stid = Some (reqid, arg) →
        (∃ outgoing, owner_at tl stid2 = Some
          (reqid, InProgress, (Some (reqid, arg.1, arg.2), outgoing)))) ∧
      f stid_helper = Some stid_helpee) →
    reqmap_rel
      (<[stid_helper := (helper1, None)]>
        (<[stid_helpee := (helpee1, Some
          (ThreadOwner phase (reqid, Done ret, (None, outgoing))))]> tl))
      (<[reqid := Done ret]> reqmap).
  Proof using H H0 _I _S crisG0 jobs mn msk Γ Σ α β τ.
    intros Hhelper Hhelpee [Hnodup [_ [Hrel1 Hrel2]]] [f [Hinj [Hf1 [Hf2 Hfstid]]]].
    apply list_lookup_fmap_Some in Hhelper as [[? o] [Hhelper ?]]; ss; subst o.
    apply list_lookup_fmap_Some in Hhelpee as [[? o] [Hhelpee ?]]; ss; subst o.
    pose proof (helper_at_lookup _ _ _ _ Hhelper) as HhelperAt; cbn in HhelperAt.
    pose proof (owner_at_lookup _ _ _ _ Hhelper) as HhelperOwnerAt;
      cbn in HhelperOwnerAt.
    pose proof (helper_at_lookup _ _ _ _ Hhelpee) as HhelpeeHelperAt;
      cbn in HhelpeeHelperAt.
    pose proof (owner_at_lookup _ _ _ _ Hhelpee) as HhelpeeAt; cbn in HhelpeeAt.
    apply lookup_lt_Some in Hhelper as Hhelperlen. apply lookup_lt_Some in Hhelpee as Hhelpeelen.
    assert (stid_helpee ≠ stid_helper) by (ii; clarify).
    split.
    { apply requests_id; eauto.
      eapply elem_of_list_split_length in Hhelpee as [? [? [-> ->]]].
      revert Hnodup; rewrite insert_app_r_alt // Nat.sub_diag /= !requests_app //.
    }
    splits.
    { exists (λ x, if (decide (x = stid_helper)) then None else f x); splits.
      { intros x y; repeat case_decide; subst; auto; ii; des; ss. }
      { intros stid; case_decide; subst.
        { rewrite helper_at_insert_eq ?length_insert //=.
          split; intros [x Hx]; discriminate. }
        rewrite Hf1 helper_at_insert_ne; [|congruence].
        destruct (decide (stid = stid_helpee)) as [->|?].
        { rewrite HhelpeeHelperAt helper_at_insert_eq //=. }
        rewrite helper_at_insert_ne //.
      }
      intros stid stid2 reqid0 arg0 Hmap Hhelp.
      destruct (decide (stid = stid_helper)) as [->|Hstidhelper].
      { cbn in Hmap. des_ifs. }
      rewrite helper_at_insert_ne in Hhelp; [|congruence].
      assert (Hhelp_old :
        helper_at tl stid = Some (reqid0, arg0)).
      { destruct (decide (stid = stid_helpee)) as [->|Hstidhelpee].
        { rewrite HhelpeeHelperAt.
          rewrite helper_at_insert_eq //= in Hhelp. }
        rewrite helper_at_insert_ne in Hhelp; [exact Hhelp|congruence]. }
      destruct (Hf2 stid stid2 reqid0 arg0 Hmap Hhelp_old)
        as [outgoing0 Howner].
      destruct (decide (stid2 = stid_helper)) as [->|Hstid2helper].
      { rewrite HhelperOwnerAt in Howner. discriminate. }
      destruct (decide (stid2 = stid_helpee)) as [->|Hstid2helpee].
      { exfalso. apply Hstidhelper. apply (Hinj stid stid_helper).
        exists stid_helpee. split; [exact Hmap|exact Hfstid]. }
      exists outgoing0.
      rewrite owner_at_insert_ne; [|congruence].
      rewrite owner_at_insert_ne //.
    }
    { intros stid reqid2 st roles HownerNew.
      destruct (decide (stid_helper = stid)) as [->|Hhelperstid].
      { rewrite owner_at_insert_eq ?length_insert //= in HownerNew. }
      rewrite owner_at_insert_ne in HownerNew; [|exact Hhelperstid].
      destruct (decide (stid_helpee = stid)) as [->|Hhelpeestid].
      { rewrite owner_at_insert_eq //= in HownerNew; clarify.
        rewrite lookup_insert //. }
      rewrite owner_at_insert_ne in HownerNew; [|exact Hhelpeestid].
      rewrite lookup_insert_ne; [eapply Hrel1; exact HownerNew|].
      intros ->.
      destruct (owner_at_Some_inv _ _ _ HownerNew) as [es [phase' Hstid]].
      revert Hhelpee; intros [tl1 [tl2 [-> ->]]]%elem_of_list_split_length.
      rewrite requests_app /= cons_app Permutation_app_swap_app in Hnodup.
      apply NoDup_cons in Hnodup; apply Hnodup.
      apply lookup_app_Some in Hstid as [Hstid|[? Hstid]].
      { apply elem_of_app; left.
        apply elem_of_list_split_length in Hstid as [? [? [-> ->]]].
        rewrite requests_app /=; set_solver-.
      }
      assert (stid - length tl1 ≠ 0).
      { lia. }
      destruct (stid - length tl1) as [|k] eqn:Hidx; first contradiction.
      cbn in Hstid.
      apply elem_of_list_split_length in Hstid as [? [? [-> ->]]].
      apply elem_of_app; right.
      rewrite requests_app //=; set_solver-.
    }
    intros rid1 N1 arg1; destruct (decide (rid1 = reqid)).
    { subst; rewrite lookup_insert; i; clarify. }
    rewrite lookup_insert_ne //; intros Hreq.
    destruct (Hrel2 rid1 N1 arg1 Hreq) as
      [stid1 [incoming [outgoing1 Howner]]].
    exists stid1, incoming, outgoing1.
    destruct (decide (stid_helper = stid1)) as [->|Hhelperstid1].
    { rewrite HhelperOwnerAt in Howner. discriminate. }
    rewrite owner_at_insert_ne; [|exact Hhelperstid1].
    destruct (decide (stid_helpee = stid1)) as [->|Hhelpeestid1].
    { rewrite HhelpeeAt in Howner. clarify. }
    rewrite owner_at_insert_ne //.
  Qed.

  Lemma reqmap_rel_Some reqmap rid tl stid es phase st no :
    tl !! stid = Some
      (es, Some (ThreadOwner phase (rid, st, no))) →
    reqmap_rel tl reqmap →
    reqmap !! rid = Some st.
  Proof using.
    rewrite /reqmap_rel; intros Hin [? [? [Hrel1 ?]]].
    apply (Hrel1 stid rid st no). rewrite /owner_at list_lookup_fmap Hin //.
  Qed.

  Lemma reqmap_rel_Some_2 tl reqmap rid N arg :
    reqmap_rel tl reqmap →
    reqmap !! rid = Some (Pend N arg) →
    ∃ stid i_s i_t phase incoming outgoing,
      tl !! stid = Some (i_s, i_t,
        Some (ThreadOwner phase
          (rid, Pend N arg, (incoming, outgoing)))).
  Proof using.
    rewrite /reqmap_rel; intros [_ [_ [_ Hsome]]] Hreq.
    destruct (Hsome rid N arg Hreq) as [stid [incoming [outgoing Howner]]].
    destruct (owner_at_Some_inv _ _ _ Howner) as
      [[i_s i_t] [phase Hlookup]].
    exists stid, i_s, i_t, phase, incoming, outgoing. exact Hlookup.
  Qed.

  Lemma reqmap_rel_pend_inprogress
      tl reqmap stid_helper stid_helpee rid N jid arg helper0 helper1
      helpee0 helpee1 phase0 phase1 outgoing :
    tl !! stid_helper = Some (helper0, None) →
    tl !! stid_helpee = Some
      (helpee0, Some
        (ThreadOwner phase0 (rid, Pend N jid, (None, outgoing)))) →
    reqmap_rel tl reqmap →
    reqmap_rel
      (<[stid_helper := (helper1, Some (ThreadHelper (rid, arg)))]>
        (<[stid_helpee := (helpee1, Some
          (ThreadOwner phase1
            (rid, InProgress,
              (Some (rid, arg.1, arg.2), outgoing))))]> tl))
      (<[rid := InProgress]> reqmap).
  Proof using H H0 _I _S crisG0 jobs mn msk Γ Σ α β τ.
    intros Hhelper Hhelpee [Hnodup [[f [Hinj [Hf1 Hf2]]] [Hrel1 Hrel2]]].
    pose proof (helper_at_lookup _ _ _ _ Hhelper) as HhelperAt; cbn in HhelperAt.
    pose proof (owner_at_lookup _ _ _ _ Hhelper) as HhelperOwnerAt;
      cbn in HhelperOwnerAt.
    pose proof (helper_at_lookup _ _ _ _ Hhelpee) as HhelpeeHelperAt;
      cbn in HhelpeeHelperAt.
    pose proof (owner_at_lookup _ _ _ _ Hhelpee) as HhelpeeAt; cbn in HhelpeeAt.
    apply lookup_lt_Some in Hhelper as Hhelperlen. apply lookup_lt_Some in Hhelpee as Hhelpeelen.
    assert (stid_helpee ≠ stid_helper) by
      (intros ->; rewrite Hhelper in Hhelpee; discriminate).
    split.
    { erewrite (requests_inr stid_helper); [|rewrite list_lookup_insert_ne //; eauto].
      revert Hhelpee; intros [tl1 [tl2 [-> ->]]]%elem_of_list_split_length.
      rewrite insert_app_r_alt // Nat.sub_diag /= requests_app /=.
      rewrite requests_app //= in Hnodup.
    }
    splits.
    { exists (λ x, if (decide (x = stid_helper)) then (Some stid_helpee) else f x); splits.
      { intros x y; repeat case_decide; subst; auto.
        { intros [z [<-%Some_inj Hy]].
          destruct (proj1 (Hf1 y) ltac:(eexists; exact Hy)) as [[rid' arg'] Hhelp].
          destruct (Hf2 y stid_helpee rid' arg' Hy Hhelp)
            as [outgoing0 Howner].
          rewrite HhelpeeAt in Howner. discriminate. }
        { intros [z [Hz <-%Some_inj]].
          destruct (proj1 (Hf1 x) ltac:(eexists; exact Hz)) as [[rid' arg'] Hhelp].
          destruct (Hf2 x stid_helpee rid' arg' Hz Hhelp)
            as [outgoing0 Howner].
          rewrite HhelpeeAt in Howner. discriminate. }
      }
      { intros stid; case_decide; subst.
        { rewrite helper_at_insert_eq ?length_insert //=; split; eauto. }
        rewrite Hf1 helper_at_insert_ne; [|congruence].
        destruct (decide (stid = stid_helpee)) as [->|?].
        { rewrite HhelpeeHelperAt helper_at_insert_eq //=. }
        rewrite helper_at_insert_ne //.
      }
      intros stid stid2 reqid0 arg0 Hmap Hhelp.
      destruct (decide (stid = stid_helper)) as [->|Hstidhelper].
      { cbn in Hmap. des_ifs; clarify.
        all: rewrite helper_at_insert_eq ?length_insert //= in Hhelp;
          clarify.
        all: eexists; rewrite owner_at_insert_ne; [|congruence].
        all: rewrite owner_at_insert_eq //=. }
      cbn in Hmap.
      rewrite helper_at_insert_ne in Hhelp; [|congruence].
      destruct (decide (stid = stid_helpee))
        as [Hstidhelpee|Hstidhelpee];
        [ rewrite Hstidhelpee helper_at_insert_eq //= in Hhelp;
          assert (Hhelp_old :
            helper_at tl stid = Some (reqid0, arg0))
            by (rewrite Hstidhelpee HhelpeeHelperAt; exact Hhelp)
        | rewrite helper_at_insert_ne in Hhelp; [|congruence];
          assert (Hhelp_old :
            helper_at tl stid = Some (reqid0, arg0))
            by exact Hhelp ].
      all: destruct (Hf2 stid stid2 reqid0 arg0 Hmap Hhelp_old)
        as [outgoing0 Howner].
      all: destruct (decide (stid2 = stid_helper))
        as [->|Hstid2helper].
      all: try (rewrite HhelperOwnerAt in Howner; discriminate).
      all: destruct (decide (stid2 = stid_helpee))
        as [->|Hstid2helpee].
      all: try (rewrite HhelpeeAt in Howner; discriminate).
      all: exists outgoing0; rewrite owner_at_insert_ne;
        [|congruence].
      all: rewrite owner_at_insert_ne //.
    }
    { intros stid reqid0 st roles HownerNew.
      destruct (decide (stid_helper = stid)) as [->|Hhelperstid].
      { rewrite owner_at_insert_eq ?length_insert //= in HownerNew. }
      rewrite owner_at_insert_ne in HownerNew; [|exact Hhelperstid].
      destruct (decide (stid_helpee = stid)) as [->|Hhelpeestid].
      { rewrite owner_at_insert_eq //= in HownerNew; clarify.
        rewrite lookup_insert //. }
      rewrite owner_at_insert_ne in HownerNew; [|exact Hhelpeestid].
      rewrite lookup_insert_ne; [eapply Hrel1; exact HownerNew|].
      intros ->.
      destruct (owner_at_Some_inv _ _ _ HownerNew) as
        [es [phase' Hstid]].
      revert Hhelpee; intros [tl1 [tl2 [-> ->]]]%elem_of_list_split_length.
      rewrite requests_app /= cons_app Permutation_app_swap_app in Hnodup.
      apply NoDup_cons in Hnodup; apply Hnodup.
      apply lookup_app_Some in Hstid as [Hstid|[? Hstid]].
      { apply elem_of_app; left.
        apply elem_of_list_split_length in Hstid as [? [? [-> ->]]].
        rewrite requests_app /=; set_solver-.
      }
      assert (stid - length tl1 ≠ 0).
      { lia. }
      destruct (stid - length tl1) as [|k] eqn:Hidx; first contradiction.
      cbn in Hstid.
      apply elem_of_list_split_length in Hstid as [? [? [-> ->]]].
      apply elem_of_app; right.
      rewrite requests_app //=; set_solver-.
    }
    intros rid1 N1 arg1; destruct (decide (rid1 = rid)).
    { subst; rewrite lookup_insert; i; clarify. }
    rewrite lookup_insert_ne //; intros Hreq.
    destruct (Hrel2 rid1 N1 arg1 Hreq) as
      [stid1 [incoming [outgoing0 Howner]]].
    exists stid1, incoming, outgoing0.
    destruct (decide (stid_helper = stid1)) as [->|Hhelperstid1].
    { rewrite HhelperOwnerAt in Howner. discriminate. }
    rewrite owner_at_insert_ne; [|exact Hhelperstid1].
    destruct (decide (stid_helpee = stid1)) as [->|Hhelpeestid1].
    { rewrite HhelpeeAt in Howner. clarify. }
    rewrite owner_at_insert_ne //.
  Qed.

  Lemma reqmap_rel_owner_pend_inprogress
      tl reqmap stid_helper stid_helpee owner_rid owner_state
      rid N jid arg helper0 helper1 helpee0 helpee1
      owner_phase0 owner_phase1 helpee_phase0 helpee_phase1
      owner_incoming helpee_outgoing :
    rid ≠ owner_rid →
    tl !! stid_helper = Some
      (helper0, Some
        (ThreadOwner owner_phase0
          (owner_rid, owner_state, (owner_incoming, None)))) →
      tl !! stid_helpee = Some
      (helpee0, Some
        (ThreadOwner helpee_phase0
          (rid, Pend N jid, (None, helpee_outgoing)))) →
    reqmap_rel tl reqmap →
    reqmap_rel
      (<[stid_helper := (helper1, Some
        (ThreadOwner owner_phase1
          (owner_rid, owner_state,
            (owner_incoming, Some (rid, arg.1, arg.2)))))]>
        (<[stid_helpee := (helpee1, Some
          (ThreadOwner helpee_phase1
            (rid, InProgress,
              (Some (rid, arg.1, arg.2), helpee_outgoing))))]> tl))
      (<[rid := InProgress]> reqmap).
  Proof using H H0 _I _S crisG0 jobs mn msk Γ Σ α β τ.
    intros Hrid Hhelper Hhelpee
      [Hnodup [[f [Hinj [Hf1 Hf2]]] [Hrel1 Hrel2]]].
    pose proof (helper_at_lookup _ _ _ _ Hhelper) as HhelperAt;
      cbn in HhelperAt.
    pose proof (owner_at_lookup _ _ _ _ Hhelper) as HhelperOwnerAt;
      cbn in HhelperOwnerAt.
    pose proof (helper_at_lookup _ _ _ _ Hhelpee) as HhelpeeHelperAt;
      cbn in HhelpeeHelperAt.
    pose proof (owner_at_lookup _ _ _ _ Hhelpee) as HhelpeeAt;
      cbn in HhelpeeAt.
    apply lookup_lt_Some in Hhelper as Hhelperlen.
    apply lookup_lt_Some in Hhelpee as Hhelpeelen.
    assert (Hne : stid_helper ≠ stid_helpee).
    { intros ->. rewrite Hhelper in Hhelpee. inversion Hhelpee.
      congruence. }
    split.
    { match goal with
      | |- NoDup (requests ?tl') =>
          replace (requests tl') with (requests tl)
      end.
      { exact Hnodup. }
      symmetry. etransitivity.
      { eapply requests_owner_update.
        rewrite list_lookup_insert_ne //. }
      eapply requests_owner_update. exact Hhelpee. }
    splits.
    { exists (λ x,
        if decide (x = stid_helper) then Some stid_helpee else f x).
      splits.
      { intros x y; repeat case_decide; subst; auto.
        { intros [z [<-%Some_inj Hy]].
          destruct (proj1 (Hf1 y) ltac:(eexists; exact Hy))
            as [[rid' arg'] Hhelp].
          destruct (Hf2 y stid_helpee rid' arg' Hy Hhelp)
            as [outgoing Howner].
          rewrite HhelpeeAt in Howner. discriminate. }
        { intros [z [Hz <-%Some_inj]].
          destruct (proj1 (Hf1 x) ltac:(eexists; exact Hz))
            as [[rid' arg'] Hhelp].
          destruct (Hf2 x stid_helpee rid' arg' Hz Hhelp)
            as [outgoing Howner].
          rewrite HhelpeeAt in Howner. discriminate. } }
      { intros stid; case_decide; subst.
        { rewrite helper_at_insert_eq ?length_insert //=. }
        rewrite Hf1 helper_at_insert_ne; [|congruence].
        destruct (decide (stid = stid_helpee)) as [->|Hstidhelpee].
        { rewrite HhelpeeHelperAt helper_at_insert_eq //=. }
        rewrite helper_at_insert_ne //. }
      intros stid stid2 reqid arg0 Hmap Hhelp.
      destruct (decide (stid = stid_helper)) as [->|Hstidhelper].
      { cbn in Hmap. des_ifs; clarify.
        all: rewrite helper_at_insert_eq ?length_insert //= in Hhelp;
          clarify.
        all: eexists.
        all: rewrite owner_at_insert_ne; [|congruence].
        all: rewrite owner_at_insert_eq //=. }
      cbn in Hmap.
      rewrite helper_at_insert_ne in Hhelp; [|congruence].
      assert (Hhelp_old :
        helper_at tl stid = Some (reqid, arg0)).
      { destruct (decide (stid = stid_helpee)) as [->|Hstidhelpee].
        { rewrite helper_at_insert_eq //= in Hhelp.
          rewrite HhelpeeHelperAt. exact Hhelp. }
        rewrite helper_at_insert_ne in Hhelp; [exact Hhelp|congruence]. }
      destruct (Hf2 stid stid2 reqid arg0 Hmap Hhelp_old)
        as [outgoing Howner].
      destruct (decide (stid2 = stid_helper)) as [->|Hstid2helper].
      { rewrite HhelperOwnerAt in Howner; clarify.
        exists (Some (rid, arg.1, arg.2)).
        rewrite owner_at_insert_eq ?length_insert //=. }
      destruct (decide (stid2 = stid_helpee)) as [->|Hstid2helpee].
      { rewrite HhelpeeAt in Howner. discriminate. }
      exists outgoing. rewrite owner_at_insert_ne; [|congruence].
      rewrite owner_at_insert_ne //. }
    { intros stid reqid st roles HownerNew.
      destruct (decide (stid_helper = stid)) as [->|Hhelperstid].
      { rewrite owner_at_insert_eq ?length_insert //= in HownerNew;
          clarify.
        rewrite lookup_insert_ne.
        { eapply Hrel1. exact HhelperOwnerAt. }
        congruence. }
      rewrite owner_at_insert_ne in HownerNew;
        [|exact Hhelperstid].
      destruct (decide (stid_helpee = stid)) as [->|Hhelpeestid].
      { rewrite owner_at_insert_eq //= in HownerNew; clarify.
        rewrite lookup_insert //. }
      rewrite owner_at_insert_ne in HownerNew;
        [|exact Hhelpeestid].
      rewrite lookup_insert_ne.
      { eapply Hrel1. exact HownerNew. }
      intros ->.
      destruct (owner_at_Some_inv _ _ _ HownerNew)
        as [es [phase' Hstid]].
      revert Hhelpee;
        intros [tl1 [tl2 [-> ->]]]%elem_of_list_split_length.
      rewrite requests_app /= cons_app Permutation_app_swap_app in Hnodup.
      apply NoDup_cons in Hnodup; apply Hnodup.
      apply lookup_app_Some in Hstid as [Hstid|[? Hstid]].
      { apply elem_of_app; left.
        apply elem_of_list_split_length in Hstid
          as [? [? [-> ->]]].
        rewrite requests_app /=; set_solver-. }
      assert (Hsub : stid - length tl1 ≠ 0).
      { lia. }
      destruct (stid - length tl1) as [|k] eqn:Hidx;
        first contradiction.
      cbn in Hstid.
      apply elem_of_list_split_length in Hstid
        as [? [? [-> ->]]].
      apply elem_of_app; right.
      rewrite requests_app //=; set_solver-. }
    intros rid1 N1 arg1; destruct (decide (rid1 = rid)) as [->|Hrid1].
    { rewrite lookup_insert. intros Hstate; clarify. }
    rewrite lookup_insert_ne //; intros Hreq.
    destruct (Hrel2 rid1 N1 arg1 Hreq)
      as [stid1 [incoming [outgoing Howner]]].
    destruct (decide (stid_helper = stid1)) as [->|Hhelperstid1].
    { rewrite HhelperOwnerAt in Howner; clarify.
		      exists stid1, incoming, (Some (rid, arg.1, arg.2)).
      rewrite owner_at_insert_eq ?length_insert //=. }
    destruct (decide (stid_helpee = stid1)) as [->|Hhelpeestid1].
    { rewrite HhelpeeAt in Howner; clarify. }
    exists stid1, incoming, outgoing.
    rewrite owner_at_insert_ne; [|exact Hhelperstid1].
    rewrite owner_at_insert_ne //.
  Qed.

  Lemma reqmap_rel_owner_inprogress_done
      tl reqmap stid_helper stid_helpee owner_rid owner_state
      rid arg ret helper0 helper1 helpee0 helpee1
      owner_phase0 owner_phase1 helpee_phase owner_incoming
      helpee_outgoing :
    rid ≠ owner_rid →
    tl !! stid_helper = Some
      (helper0, Some
        (ThreadOwner owner_phase0
          (owner_rid, owner_state,
            (owner_incoming, Some (rid, arg.1, arg.2))))) →
    tl !! stid_helpee = Some
      (helpee0, Some
        (ThreadOwner helpee_phase
          (rid, InProgress,
            (Some (rid, arg.1, arg.2), helpee_outgoing)))) →
    reqmap_rel tl reqmap →
    (∃ (f : nat → option nat),
      Inj (=) (λ x y, ∃ z, x = Some z ∧ y = Some z) f ∧
      (∀ stid, is_Some (f stid) ↔ is_Some (helper_at tl stid)) ∧
      (∀ stid stid2 reqid arg, f stid = Some stid2 →
        helper_at tl stid = Some (reqid, arg) →
        (∃ outgoing, owner_at tl stid2 = Some
          (reqid, InProgress,
            (Some (reqid, arg.1, arg.2), outgoing)))) ∧
      f stid_helper = Some stid_helpee) →
    reqmap_rel
      (<[stid_helper := (helper1, Some
        (ThreadOwner owner_phase1
          (owner_rid, owner_state, (owner_incoming, None))))]>
        (<[stid_helpee := (helpee1, Some
          (ThreadOwner helpee_phase
            (rid, Done ret, (None, helpee_outgoing))))]> tl))
      (<[rid := Done ret]> reqmap).
  Proof using H H0 _I _S crisG0 jobs mn msk Γ Σ α β τ.
    intros Hrid Hhelper Hhelpee
      [Hnodup [_ [Hrel1 Hrel2]]]
      [f [Hinj [Hf1 [Hf2 Hfstid]]]].
    pose proof (helper_at_lookup _ _ _ _ Hhelper) as HhelperAt;
      cbn in HhelperAt.
    pose proof (owner_at_lookup _ _ _ _ Hhelper) as HhelperOwnerAt;
      cbn in HhelperOwnerAt.
    pose proof (helper_at_lookup _ _ _ _ Hhelpee) as HhelpeeHelperAt;
      cbn in HhelpeeHelperAt.
    pose proof (owner_at_lookup _ _ _ _ Hhelpee) as HhelpeeAt;
      cbn in HhelpeeAt.
    apply lookup_lt_Some in Hhelper as Hhelperlen.
    apply lookup_lt_Some in Hhelpee as Hhelpeelen.
    assert (Hne : stid_helper ≠ stid_helpee).
    { intros ->. rewrite Hhelper in Hhelpee. inversion Hhelpee; congruence. }
    split.
    { match goal with
      | |- NoDup (requests ?tl') =>
          replace (requests tl') with (requests tl)
      end.
      { exact Hnodup. }
      symmetry. etransitivity.
      { eapply requests_owner_update.
        rewrite list_lookup_insert_ne //. }
      eapply requests_owner_update. exact Hhelpee. }
    splits.
    { exists (λ x, if decide (x = stid_helper) then None else f x).
      splits.
      { intros x y; repeat case_decide; subst; auto; ii; des; ss. }
      { intros stid; case_decide; subst.
        { rewrite helper_at_insert_eq ?length_insert //=.
          split; intros [x Hx]; discriminate. }
        rewrite Hf1 helper_at_insert_ne; [|congruence].
        destruct (decide (stid = stid_helpee)) as [->|Hstidhelpee].
        { rewrite HhelpeeHelperAt helper_at_insert_eq //=. }
        rewrite helper_at_insert_ne //. }
      intros stid stid2 reqid arg0 Hmap Hhelp.
      destruct (decide (stid = stid_helper)) as [->|Hstidhelper].
      { cbn in Hmap. des_ifs. }
      rewrite helper_at_insert_ne in Hhelp; [|congruence].
      assert (Hhelp_old :
        helper_at tl stid = Some (reqid, arg0)).
      { destruct (decide (stid = stid_helpee)) as [->|Hstidhelpee].
        { rewrite HhelpeeHelperAt.
          rewrite helper_at_insert_eq //= in Hhelp. }
        rewrite helper_at_insert_ne in Hhelp; [exact Hhelp|congruence]. }
      destruct (Hf2 stid stid2 reqid arg0 Hmap Hhelp_old)
        as [outgoing Howner].
      destruct (decide (stid2 = stid_helper)) as [->|Hstid2helper].
      { rewrite HhelperOwnerAt in Howner; clarify.
        exists None. rewrite owner_at_insert_eq ?length_insert //=. }
      destruct (decide (stid2 = stid_helpee)) as [->|Hstid2helpee].
      { exfalso. apply Hstidhelper. apply (Hinj stid stid_helper).
        exists stid_helpee. split; [exact Hmap|exact Hfstid]. }
      exists outgoing. rewrite owner_at_insert_ne; [|congruence].
      rewrite owner_at_insert_ne //. }
    { intros stid reqid st roles HownerNew.
      destruct (decide (stid_helper = stid)) as [->|Hhelperstid].
      { rewrite owner_at_insert_eq ?length_insert //= in HownerNew;
          clarify.
        rewrite lookup_insert_ne.
        { eapply Hrel1. exact HhelperOwnerAt. }
        congruence. }
      rewrite owner_at_insert_ne in HownerNew;
        [|exact Hhelperstid].
      destruct (decide (stid_helpee = stid)) as [->|Hhelpeestid].
      { rewrite owner_at_insert_eq //= in HownerNew; clarify.
        rewrite lookup_insert //. }
      rewrite owner_at_insert_ne in HownerNew;
        [|exact Hhelpeestid].
      rewrite lookup_insert_ne.
      { eapply Hrel1. exact HownerNew. }
      intros ->.
      destruct (owner_at_Some_inv _ _ _ HownerNew)
        as [es [phase' Hstid]].
      revert Hhelpee;
        intros [tl1 [tl2 [-> ->]]]%elem_of_list_split_length.
      rewrite requests_app /= cons_app Permutation_app_swap_app in Hnodup.
      apply NoDup_cons in Hnodup; apply Hnodup.
      apply lookup_app_Some in Hstid as [Hstid|[? Hstid]].
      { apply elem_of_app; left.
        apply elem_of_list_split_length in Hstid
          as [? [? [-> ->]]].
        rewrite requests_app /=; set_solver-. }
      assert (Hsub : stid - length tl1 ≠ 0).
      { lia. }
      destruct (stid - length tl1) as [|k] eqn:Hidx;
        first contradiction.
      cbn in Hstid.
      apply elem_of_list_split_length in Hstid
        as [? [? [-> ->]]].
      apply elem_of_app; right.
      rewrite requests_app //=; set_solver-. }
    intros rid1 N1 arg1; destruct (decide (rid1 = rid)) as [->|Hrid1].
    { rewrite lookup_insert. intros Hstate; clarify. }
    rewrite lookup_insert_ne //; intros Hreq.
    destruct (Hrel2 rid1 N1 arg1 Hreq)
      as [stid1 [incoming [outgoing Howner]]].
    destruct (decide (stid_helper = stid1)) as [->|Hhelperstid1].
    { rewrite HhelperOwnerAt in Howner; clarify.
		      exists stid1, incoming, None.
      rewrite owner_at_insert_eq ?length_insert //=. }
    destruct (decide (stid_helpee = stid1)) as [->|Hhelpeestid1].
    { rewrite HhelpeeAt in Howner; clarify. }
    exists stid1, incoming, outgoing.
    rewrite owner_at_insert_ne; [|exact Hhelperstid1].
    rewrite owner_at_insert_ne //.
  Qed.

  Lemma reqmap_rel_owner_id_2
      tl reqmap stid_helper stid_helpee owner_rid owner_state
      rid arg arg2 helper0 helper1 helpee0 helpee1
      owner_phase helpee_phase owner_incoming helpee_outgoing :
    rid ≠ owner_rid →
    tl !! stid_helper = Some
      (helper0, Some
        (ThreadOwner owner_phase
          (owner_rid, owner_state,
            (owner_incoming, Some (rid, arg.1, arg.2))))) →
    tl !! stid_helpee = Some
      (helpee0, Some
        (ThreadOwner helpee_phase
          (rid, InProgress,
            (Some (rid, arg.1, arg.2), helpee_outgoing)))) →
    reqmap_rel tl reqmap →
    (∃ (f : nat → option nat),
      Inj (=) (λ x y, ∃ z, x = Some z ∧ y = Some z) f ∧
      (∀ stid, is_Some (f stid) ↔ is_Some (helper_at tl stid)) ∧
      (∀ stid stid2 reqid arg, f stid = Some stid2 →
        helper_at tl stid = Some (reqid, arg) →
        (∃ outgoing, owner_at tl stid2 = Some
          (reqid, InProgress,
            (Some (reqid, arg.1, arg.2), outgoing)))) ∧
      f stid_helper = Some stid_helpee) →
    reqmap_rel
      (<[stid_helper := (helper1, Some
        (ThreadOwner owner_phase
          (owner_rid, owner_state,
            (owner_incoming, Some (rid, arg2.1, arg2.2)))))]>
        (<[stid_helpee := (helpee1, Some
          (ThreadOwner helpee_phase
            (rid, InProgress,
              (Some (rid, arg2.1, arg2.2), helpee_outgoing))))]> tl))
      reqmap.
  Proof using H H0 _I _S crisG0 jobs mn msk Γ Σ α β τ.
    intros Hrid Hhelper Hhelpee
      [Hnodup [_ [Hrel1 Hrel2]]]
      [f [Hinj [Hf1 [Hf2 Hfstid]]]].
    pose proof (helper_at_lookup _ _ _ _ Hhelper) as HhelperAt;
      cbn in HhelperAt.
    pose proof (owner_at_lookup _ _ _ _ Hhelper) as HhelperOwnerAt;
      cbn in HhelperOwnerAt.
    pose proof (helper_at_lookup _ _ _ _ Hhelpee) as HhelpeeHelperAt;
      cbn in HhelpeeHelperAt.
    pose proof (owner_at_lookup _ _ _ _ Hhelpee) as HhelpeeAt;
      cbn in HhelpeeAt.
    apply lookup_lt_Some in Hhelper as Hhelperlen.
    apply lookup_lt_Some in Hhelpee as Hhelpeelen.
    assert (Hne : stid_helper ≠ stid_helpee).
    { intros ->. rewrite Hhelper in Hhelpee. inversion Hhelpee; congruence. }
    split.
    { match goal with
      | |- NoDup (requests ?tl') =>
          replace (requests tl') with (requests tl)
      end.
      { exact Hnodup. }
      symmetry. etransitivity.
      { eapply requests_owner_update.
        rewrite list_lookup_insert_ne //. }
      eapply requests_owner_update. exact Hhelpee. }
    splits.
    { exists f; splits; first exact Hinj.
      { intros stid. rewrite Hf1.
        destruct (decide (stid = stid_helper)) as [->|Hstidhelper].
        { rewrite HhelperAt helper_at_insert_eq ?length_insert //=. }
        rewrite helper_at_insert_ne; [|congruence].
        destruct (decide (stid = stid_helpee)) as [->|Hstidhelpee].
        { rewrite HhelpeeHelperAt helper_at_insert_eq //=. }
        rewrite helper_at_insert_ne //. }
      intros stid stid2 reqid arg0 Hmap Hhelp.
      destruct (decide (stid = stid_helper)) as [->|Hstidhelper].
      { rewrite helper_at_insert_eq ?length_insert //= in Hhelp;
          clarify.
		        exists helpee_outgoing. rewrite owner_at_insert_ne; [|congruence].
        rewrite owner_at_insert_eq //=. }
      rewrite helper_at_insert_ne in Hhelp; [|congruence].
      assert (Hhelp_old :
        helper_at tl stid = Some (reqid, arg0)).
      { destruct (decide (stid = stid_helpee)) as [->|Hstidhelpee].
        { rewrite HhelpeeHelperAt.
          rewrite helper_at_insert_eq //= in Hhelp. }
        rewrite helper_at_insert_ne in Hhelp; [exact Hhelp|congruence]. }
      destruct (Hf2 stid stid2 reqid arg0 Hmap Hhelp_old)
        as [outgoing Howner].
      destruct (decide (stid2 = stid_helper)) as [->|Hstid2helper].
      { rewrite HhelperOwnerAt in Howner; clarify.
        exists (Some (rid, arg2.1, arg2.2)).
        rewrite owner_at_insert_eq ?length_insert //=. }
      destruct (decide (stid2 = stid_helpee)) as [->|Hstid2helpee].
      { exfalso. apply Hstidhelper. apply (Hinj stid stid_helper).
        exists stid_helpee. split; [exact Hmap|exact Hfstid]. }
      exists outgoing. rewrite owner_at_insert_ne; [|congruence].
      rewrite owner_at_insert_ne //. }
    { intros stid reqid st roles HownerNew.
      destruct (decide (stid_helper = stid)) as [->|Hhelperstid].
      { rewrite owner_at_insert_eq ?length_insert //= in HownerNew;
          clarify.
        eapply Hrel1. exact HhelperOwnerAt. }
      rewrite owner_at_insert_ne in HownerNew;
        [|exact Hhelperstid].
      destruct (decide (stid_helpee = stid)) as [->|Hhelpeestid].
      { rewrite owner_at_insert_eq //= in HownerNew; clarify.
        eapply Hrel1. exact HhelpeeAt. }
      rewrite owner_at_insert_ne in HownerNew;
        [|exact Hhelpeestid].
      eapply Hrel1. exact HownerNew. }
    intros rid1 N1 arg1 Hreq.
    destruct (Hrel2 rid1 N1 arg1 Hreq)
      as [stid1 [incoming [outgoing Howner]]].
    destruct (decide (stid_helper = stid1)) as [->|Hhelperstid1].
    { rewrite HhelperOwnerAt in Howner; clarify.
		      exists stid1, incoming, (Some (rid, arg2.1, arg2.2)).
      rewrite owner_at_insert_eq ?length_insert //=. }
    destruct (decide (stid_helpee = stid1)) as [->|Hhelpeestid1].
    { rewrite HhelpeeAt in Howner; clarify. }
    exists stid1, incoming, outgoing.
    rewrite owner_at_insert_ne; [|exact Hhelperstid1].
    rewrite owner_at_insert_ne //.
  Qed.

  Lemma reqmap_rel_done_2 tl stid rid st es0 es1 reqmap ret phase :
    tl !! stid = Some
      (es0, Some (ThreadOwner phase (rid, st, (None, None)))) →
    reqmap_rel tl reqmap →
    reqmap_rel (<[stid := (es1, None)]> tl) (<[rid := Done ret]> reqmap).
  Proof using.
    intros Hin [Hnodup [Hrel0 [Hrel1 Hrel2]]]; eapply lookup_lt_Some in Hin as Hlen.
    pose proof (owner_at_lookup _ _ _ _ Hin) as HownerAt; cbn in HownerAt.
    pose proof (helper_at_lookup _ _ _ _ Hin) as HhelperAt; cbn in HhelperAt.
    split.
    { revert Hin; intros [tl1 [tl2 [-> ?]]]%elem_of_list_split_length.
      rewrite -(Nat.add_0_r stid); subst stid; rewrite insert_app_r /=.
      revert Hnodup; rewrite !requests_app /= cons_app Permutation_app_swap_app.
      rewrite NoDup_cons; by intros [??].
    }
    splits.
    { destruct Hrel0 as [f [Hinj [Hf1 Hf2]]]; exists f; splits; first done.
      { intros stid1. rewrite Hf1. destruct (decide (stid1 = stid)) as [->|Hne].
        { rewrite HhelperAt helper_at_insert_eq //=; split; intros [x Hx]; discriminate. }
        rewrite helper_at_insert_ne //.
      }
      intros stid1 stid2 reqid0 arg0 Hmap Hhelp.
      destruct (decide (stid1 = stid)) as [->|Hstid1].
      { rewrite helper_at_insert_eq //= in Hhelp. }
      rewrite helper_at_insert_ne in Hhelp; [|congruence].
      destruct (Hf2 stid1 stid2 reqid0 arg0 Hmap Hhelp) as [outgoing Howner].
      destruct (decide (stid2 = stid)) as [->|Hstid2].
      { rewrite HownerAt in Howner. discriminate. }
      exists outgoing. rewrite owner_at_insert_ne; [exact Howner|congruence].
    }
    { intros stid1 rid1 st1 roles HownerNew.
      destruct (decide (stid = stid1)) as [->|Heq].
      { rewrite owner_at_insert_eq //= in HownerNew. }
      rewrite owner_at_insert_ne in HownerNew; [|exact Heq].
      rewrite lookup_insert_ne; [eapply Hrel1; exact HownerNew|].
      intros ->.
      destruct (owner_at_Some_inv _ _ _ HownerNew) as
        [es [phase' Hstid1]].
      clear -Γ Hin Hstid1 Hnodup Heq.
      revert Hin; intros [tl1 [tl2 [-> ->]]]%elem_of_list_split_length.
      rewrite requests_app /= in Hnodup.
      apply lookup_app_Some in Hstid1 as [Hstid1|[? Hstid2]].
      { apply elem_of_list_split_length in Hstid1 as [? [? [-> ?]]].
        rewrite requests_app /= NoDup_app in Hnodup.
        destruct Hnodup as [? [Hnodup ?]]; specialize (Hnodup rid1); set_solver.
      }
      assert (Hsub : stid1 - length tl1 ≠ 0).
      { apply Nat.sub_gt.
        destruct (proj1 (Nat.lt_eq_cases _ _) H) as [Hlt|Heq'].
        { exact Hlt. }
        exfalso. apply Heq. exact Heq'. }
      destruct (stid1 - length tl1) as [|k] eqn:Hidx; first contradiction.
      cbn in Hstid2.
      apply elem_of_list_split_length in Hstid2 as [? [? [-> ?]]].
      rewrite requests_app /= NoDup_app in Hnodup.
      destruct Hnodup as [? [_ Hnodup]]. apply NoDup_cons in Hnodup; set_solver.
    }
    intros rid1 N1; destruct (decide (rid1 = rid)).
    { subst; rewrite lookup_insert; i; clarify. }
    rewrite lookup_insert_ne //; intros arg1 Hreq.
    destruct (Hrel2 rid1 N1 arg1 Hreq) as [stid1 [incoming [outgoing Howner]]].
    exists stid1, incoming, outgoing.
    destruct (decide (stid = stid1)) as [->|Hne].
    { rewrite HownerAt in Howner. clarify. }
    rewrite owner_at_insert_ne //.
  Qed.

	  Lemma reqmap_rel_pend
	      tl reqmap stid es0 es1 rid st N arg outgoing phase0 phase1 :
	    tl !! stid = Some
	      (es0, Some
	        (ThreadOwner phase0 (rid, Pend N arg, (None, outgoing)))) →
	    reqmap_rel tl reqmap →
	    reqmap_rel
	      (<[stid := (es1, Some
	        (ThreadOwner phase1 (rid, st, (None, outgoing))))]> tl)
	      (<[rid := st]> reqmap).
  Proof using.
    intros Hin [Hnodup [[f [Hinj [Hf1 Hf2]]] [Hrel1 Hrel2]]].
    apply lookup_lt_Some in Hin as Hlen.
    pose proof (owner_at_lookup _ _ _ _ Hin) as HownerAt; cbn in HownerAt.
    pose proof (helper_at_lookup _ _ _ _ Hin) as HhelperAt; cbn in HhelperAt.
	    assert (Hhelpers : ∀ i,
	      helper_at
	        (<[stid := (es1, Some
	          (ThreadOwner phase1 (rid, st, (None, outgoing))))]> tl) i =
	      helper_at tl i).
    { intros i. destruct (decide (i = stid)) as [->|Hne].
      { rewrite helper_at_insert_eq // HhelperAt //. }
      rewrite helper_at_insert_ne //; congruence. }
    split.
    { revert Hin; intros [tl1 [tl2 [-> ?]]]%elem_of_list_split_length.
      rewrite -(Nat.add_0_r stid); subst stid; rewrite insert_app_r; cbn.
      revert Hnodup; rewrite /requests ?foldr_app //.
    }
    splits.
    { exists f; splits; first exact Hinj.
      { intros i. rewrite Hf1 Hhelpers //. }
      intros i j reqid0 arg0 Hmap Hhelp.
      rewrite Hhelpers in Hhelp.
      destruct (Hf2 i j reqid0 arg0 Hmap Hhelp) as [outgoing0 Howner].
      destruct (decide (j = stid)) as [->|Hne].
      { rewrite HownerAt in Howner. discriminate. }
      exists outgoing0. rewrite owner_at_insert_ne; [exact Howner|congruence].
    }
    { intros stid1 rid1 st1 roles HownerNew.
      destruct (decide (stid = stid1)) as [->|Heq].
      { rewrite owner_at_insert_eq //= in HownerNew; clarify.
        rewrite lookup_insert //. }
      rewrite owner_at_insert_ne in HownerNew; [|exact Heq].
      rewrite lookup_insert_ne; [eapply Hrel1; exact HownerNew|].
      intros ->.
      destruct (owner_at_Some_inv _ _ _ HownerNew) as
        [es [phase' Hstid1]].
      clear -Γ Hin Hstid1 Hnodup Heq.
      revert Hin; intros [tl1 [tl2 [-> ->]]]%elem_of_list_split_length.
      rewrite requests_app /= in Hnodup.
      apply lookup_app_Some in Hstid1 as [Hstid1|[? Hstid2]].
      { apply elem_of_list_split_length in Hstid1 as [? [? [-> ?]]].
        rewrite requests_app /= NoDup_app in Hnodup.
        destruct Hnodup as [? [Hnodup ?]]; specialize (Hnodup rid1); set_solver. }
      assert (Hsub : stid1 - length tl1 ≠ 0).
      { apply Nat.sub_gt.
        destruct (proj1 (Nat.lt_eq_cases _ _) H) as [Hlt|Heq'].
        { exact Hlt. }
        exfalso. apply Heq. exact Heq'. }
      destruct (stid1 - length tl1) as [|k] eqn:Hidx; first contradiction.
      cbn in Hstid2.
      apply elem_of_list_split_length in Hstid2 as [? [? [-> ?]]].
      rewrite requests_app /= NoDup_app in Hnodup.
      destruct Hnodup as [? [_ Hnodup]]. apply NoDup_cons in Hnodup; set_solver.
    }
    intros rid1 N1 arg1; destruct (decide (rid1 = rid)) as [->|Hrid].
    { rewrite lookup_insert. intros Hstate; clarify.
      exists stid, None, outgoing. rewrite owner_at_insert_eq //=. }
    rewrite lookup_insert_ne //; intros Hreq.
    destruct (Hrel2 rid1 N1 arg1 Hreq) as
      [stid1 [incoming [outgoing1 Howner]]].
    exists stid1, incoming, outgoing1.
    destruct (decide (stid = stid1)) as [->|Hne].
    { rewrite HownerAt in Howner. clarify. }
    rewrite owner_at_insert_ne //.
  Qed.

  Lemma reqmap_rel_inprogress_pend
      tl reqmap stid es0 es1 rid N arg phase0 phase1 :
    tl !! stid = Some
      (es0, Some
        (ThreadOwner phase0 (rid, InProgress, (None, None)))) →
    reqmap_rel tl reqmap →
    reqmap_rel
      (<[stid := (es1, Some
        (ThreadOwner phase1 (rid, Pend N arg, (None, None))))]> tl)
      (<[rid := Pend N arg]> reqmap).
  Proof using.
    intros Hin [Hnodup [[f [Hinj [Hf1 Hf2]]] [Hrel1 Hrel2]]].
    apply lookup_lt_Some in Hin as Hlen.
    pose proof (owner_at_lookup _ _ _ _ Hin) as HownerAt; cbn in HownerAt.
    pose proof (helper_at_lookup _ _ _ _ Hin) as HhelperAt; cbn in HhelperAt.
    assert (Hhelpers : ∀ i,
      helper_at
        (<[stid := (es1, Some
          (ThreadOwner phase1 (rid, Pend N arg, (None, None))))]> tl) i =
      helper_at tl i).
    { intros i. destruct (decide (i = stid)) as [->|Hne].
      { rewrite helper_at_insert_eq // HhelperAt //. }
      rewrite helper_at_insert_ne //; congruence. }
    split.
    { revert Hin; intros [tl1 [tl2 [-> ?]]]%elem_of_list_split_length.
      rewrite -(Nat.add_0_r stid); subst stid; rewrite insert_app_r; cbn.
      revert Hnodup; rewrite /requests ?foldr_app //. }
    splits.
    { exists f; splits; first exact Hinj.
      { intros i. rewrite Hf1 Hhelpers //. }
      intros i j reqid0 arg0 Hmap Hhelp.
      rewrite Hhelpers in Hhelp.
      destruct (Hf2 i j reqid0 arg0 Hmap Hhelp) as [outgoing Howner].
      destruct (decide (j = stid)) as [->|Hne].
      { rewrite HownerAt in Howner. discriminate. }
      exists outgoing. rewrite owner_at_insert_ne; [exact Howner|congruence]. }
    { intros stid1 rid1 st1 roles HownerNew.
      destruct (decide (stid = stid1)) as [->|Heq].
      { rewrite owner_at_insert_eq //= in HownerNew; clarify.
        rewrite lookup_insert //. }
      rewrite owner_at_insert_ne in HownerNew; [|exact Heq].
      rewrite lookup_insert_ne; [eapply Hrel1; exact HownerNew|].
      intros ->.
      destruct (owner_at_Some_inv _ _ _ HownerNew) as
        [es [phase' Hstid1]].
      clear -Γ Hin Hstid1 Hnodup Heq.
      revert Hin; intros [tl1 [tl2 [-> ->]]]%elem_of_list_split_length.
      rewrite requests_app /= in Hnodup.
      apply lookup_app_Some in Hstid1 as [Hstid1|[? Hstid2]].
      { apply elem_of_list_split_length in Hstid1 as [? [? [-> ?]]].
        rewrite requests_app /= NoDup_app in Hnodup.
        destruct Hnodup as [? [Hnodup ?]]; specialize (Hnodup rid1); set_solver. }
      assert (Hsub : stid1 - length tl1 ≠ 0).
      { apply Nat.sub_gt.
        destruct (proj1 (Nat.lt_eq_cases _ _) H) as [Hlt|Heq'].
        { exact Hlt. }
        exfalso. apply Heq. exact Heq'. }
      destruct (stid1 - length tl1) as [|k] eqn:Hidx; first contradiction.
      cbn in Hstid2.
      apply elem_of_list_split_length in Hstid2 as [? [? [-> ?]]].
      rewrite requests_app /= NoDup_app in Hnodup.
      destruct Hnodup as [? [_ Hnodup]]. apply NoDup_cons in Hnodup; set_solver. }
    intros rid1 N1 arg1; destruct (decide (rid1 = rid)) as [->|Hrid].
    { rewrite lookup_insert. intros Hstate; clarify.
      exists stid, None, None. rewrite owner_at_insert_eq //=. }
    rewrite lookup_insert_ne //; intros Hreq.
    destruct (Hrel2 rid1 N1 arg1 Hreq) as
      [stid1 [incoming [outgoing Howner]]].
    exists stid1, incoming, outgoing.
    destruct (decide (stid = stid1)) as [->|Hne].
    { rewrite HownerAt in Howner. discriminate. }
    rewrite owner_at_insert_ne //.
  Qed.

  Lemma reqmap_rel_done tl stid rid es0 es1 reqmap ret phase :
    tl !! stid = Some
      (es0, Some (ThreadOwner phase (rid, Done ret, (None, None)))) →
    reqmap_rel tl reqmap →
    reqmap_rel (<[stid := (es1, None)]> tl) (reqmap).
  Proof using.
    intros Hin [Hnodup [Hrel0 [Hrel1 Hrel2]]]. eapply lookup_lt_Some in Hin as Hlen.
    pose proof (owner_at_lookup _ _ _ _ Hin) as HownerAt; cbn in HownerAt.
    pose proof (helper_at_lookup _ _ _ _ Hin) as HhelperAt; cbn in HhelperAt.
    split.
    { revert Hin; intros [tl1 [tl2 [-> ?]]]%elem_of_list_split_length.
      rewrite -(Nat.add_0_r stid); subst stid; rewrite insert_app_r /=.
      revert Hnodup; rewrite !requests_app /= cons_app Permutation_app_swap_app.
      rewrite NoDup_cons; by intros [??].
    }
    splits.
    { destruct Hrel0 as [f [Hinj [Hf1 Hf2]]]; exists f; splits; first done.
      { intros stid1. rewrite Hf1. destruct (decide (stid1 = stid)) as [->|Hne].
        { rewrite HhelperAt helper_at_insert_eq //=; split; intros [x Hx]; discriminate. }
        rewrite helper_at_insert_ne //.
      }
      intros stid1 stid2 reqid0 arg0 Hmap Hhelp.
      destruct (decide (stid1 = stid)) as [->|Hstid1].
      { rewrite helper_at_insert_eq //= in Hhelp. }
      rewrite helper_at_insert_ne in Hhelp; [|congruence].
      destruct (Hf2 stid1 stid2 reqid0 arg0 Hmap Hhelp) as [outgoing Howner].
      destruct (decide (stid2 = stid)) as [->|Hstid2].
      { rewrite HownerAt in Howner. discriminate. }
      exists outgoing. rewrite owner_at_insert_ne; [exact Howner|congruence].
    }
    { intros stid1 rid1 st1 roles HownerNew.
      destruct (decide (stid = stid1)) as [->|Heq].
      { rewrite owner_at_insert_eq //= in HownerNew. }
      rewrite owner_at_insert_ne in HownerNew; [|exact Heq].
      eapply Hrel1; exact HownerNew.
    }
    intros rid1 N1 arg1 Hreq.
    destruct (Hrel2 rid1 N1 arg1 Hreq) as
      [stid1 [incoming [outgoing Howner]]].
    exists stid1, incoming, outgoing.
    destruct (decide (stid = stid1)) as [->|Hne].
    { rewrite HownerAt in Howner. discriminate. }
    rewrite owner_at_insert_ne //.
  Qed.

  Lemma reqmap_rel_insert_false tl reqmap rid ret :
    rid ∉ (dom reqmap) →
    reqmap_rel tl reqmap →
    reqmap_rel tl (<[rid:=Done ret]> reqmap).
  Proof using.
    intros Hrid [? [? [Hrel1 Hrel2]]]; split; first done.
    splits; eauto.
    { intros ???? Hstid%Hrel1.
      rewrite lookup_insert_ne //.
      ii; clarify; apply elem_of_dom_2 in Hstid; eauto.
    }
    intros rid1.
    destruct (decide (rid = rid1)); subst; [rewrite lookup_insert|rewrite lookup_insert_ne]; eauto.
    ii; clarify.
  Qed.

  Lemma reqmap_rel_insert_false_2 tl reqmap rid :
    rid ∉ (dom reqmap) →
    reqmap_rel tl reqmap →
    reqmap_rel tl (<[rid:=InProgress]> reqmap).
  Proof using.
    intros Hrid [? [? [Hrel1 Hrel2]]]; split; first done.
    splits; auto.
    { intros ???? Hstid%Hrel1.
      rewrite lookup_insert_ne //.
      ii; clarify; apply elem_of_dom_2 in Hstid; eauto.
    }
    intros rid1.
    destruct (decide (rid = rid1)); subst; [rewrite lookup_insert|rewrite lookup_insert_ne]; eauto.
    ii; clarify.
  Qed.

  Lemma reqmap_rel_insert_true tl reqmap stid es0 es1 rid st phase :
    rid ∉ (dom reqmap) →
    tl !! stid = Some (es0, None) →
    reqmap_rel tl reqmap →
    reqmap_rel (<[stid := (es1, Some
      (ThreadOwner phase (rid, st, (None, None))))]> tl)
      (<[rid:=st]> reqmap).
  Proof using Σ mn jobs.
    intros Hrid Hin [Hnodup [Hrel0 [Hrel1 Hrel2]]]; eapply lookup_lt_Some in Hin as Hlen.
    pose proof (owner_at_lookup _ _ _ _ Hin) as HownerAt; cbn in HownerAt.
    pose proof (helper_at_lookup _ _ _ _ Hin) as HhelperAt; cbn in HhelperAt.
    split.
    { rewrite insert_take_drop //.
      rewrite requests_app //= cons_app Permutation_app_swap_app.
      eapply take_drop_middle in Hin as Hmid; rewrite -Hmid in Hnodup; clear Hmid.
      revert Hnodup; rewrite requests_app /=.
      intros ?; apply NoDup_cons; split; eauto.
      intros [Hrid2|Hrid2]%elem_of_app;
        apply requests_in in Hrid2 as
          [stid2 [phase2 [st2 [no2 Hstid2]]]].
      { apply Hrid, elem_of_dom.
        apply list_lookup_fmap_inv in Hstid2 as [[? o] [? Hstid2]]; ss; subst o.
        rewrite (Hrel1 stid2 rid st2 no2); first done.
        apply lookup_take_Some in Hstid2 as [Hstid2 ?].
        pose proof (owner_at_lookup _ _ _ _ Hstid2) as Howner; cbn in Howner.
        exact Howner.
      }
      { apply Hrid, elem_of_dom.
        apply list_lookup_fmap_inv in Hstid2 as [[? o] [? Hstid2]]; ss; subst o.
        rewrite lookup_drop in Hstid2.
        erewrite (Hrel1 (S (stid + stid2)) rid st2 no2); first done.
        pose proof (owner_at_lookup _ _ _ _ Hstid2) as Howner; cbn in Howner.
        exact Howner.
      }
    }
    splits.
    { destruct Hrel0 as [f [Hinj [Hf1 Hf2]]]; exists f; splits; first done.
      { intros stid1. rewrite Hf1. destruct (decide (stid1 = stid)) as [->|Hne].
        { rewrite HhelperAt helper_at_insert_eq //=; split; intros [x Hx]; discriminate. }
        rewrite helper_at_insert_ne //.
      }
      intros stid1 stid2 reqid0 arg0 Hmap Hhelp.
      destruct (decide (stid1 = stid)) as [->|Hstid1].
      { rewrite helper_at_insert_eq //= in Hhelp. }
      rewrite helper_at_insert_ne in Hhelp; [|congruence].
      destruct (Hf2 stid1 stid2 reqid0 arg0 Hmap Hhelp) as [outgoing Howner].
      destruct (decide (stid2 = stid)) as [->|Hstid2].
      { rewrite HownerAt in Howner. discriminate. }
      exists outgoing. rewrite owner_at_insert_ne; [exact Howner|congruence].
    }
    { intros stid1 rid1 st1 roles HownerNew.
      destruct (decide (stid1 = stid)) as [->|Hne].
      { rewrite owner_at_insert_eq //= in HownerNew; clarify; rewrite lookup_insert //. }
      rewrite owner_at_insert_ne in HownerNew; [|congruence].
      rewrite lookup_insert_ne; [eapply Hrel1; exact HownerNew|].
      intros ->. apply Hrid, elem_of_dom.
      rewrite (Hrel1 stid1 rid1 st1 roles HownerNew) //.
    }
    intros rid1 N1 arg1. destruct (decide (rid = rid1)) as [->|Hrid1].
    { rewrite lookup_insert. intros Hstate; clarify.
      exists stid, None, None. rewrite owner_at_insert_eq //=. }
    rewrite lookup_insert_ne //; intros Hreq.
    destruct (Hrel2 rid1 N1 arg1 Hreq) as
      [stid1 [incoming [outgoing Howner]]].
    exists stid1, incoming, outgoing.
    destruct (decide (stid = stid1)) as [->|Hne].
    { rewrite HownerAt in Howner. discriminate. }
    rewrite owner_at_insert_ne //.
  Qed.

  Lemma reqmap_rel_insert_owner_pend_inprogress
      tl reqmap stid_helper stid_helpee owner_rid owner_state
      rid N jid arg helper0 helper1 helpee0 helpee1
      owner_phase helpee_phase0 helpee_phase1 helpee_outgoing :
    rid ≠ owner_rid →
    owner_rid ∉ dom reqmap →
    tl !! stid_helper = Some (helper0, None) →
    tl !! stid_helpee = Some
      (helpee0, Some
        (ThreadOwner helpee_phase0
          (rid, Pend N jid, (None, helpee_outgoing)))) →
    reqmap_rel tl reqmap →
    reqmap_rel
      (<[stid_helper := (helper1, Some
        (ThreadOwner owner_phase
          (owner_rid, owner_state,
            (None, Some (rid, arg.1, arg.2)))))]>
        (<[stid_helpee := (helpee1, Some
          (ThreadOwner helpee_phase1
            (rid, InProgress,
              (Some (rid, arg.1, arg.2), helpee_outgoing))))]> tl))
      (<[rid := InProgress]> (<[owner_rid := owner_state]> reqmap)).
  Proof using H H0 _I _S crisG0 jobs mn msk Γ Σ α β τ.
    intros Hrid Hfresh Hhelper Hhelpee Hrel.
    assert (Hinsert : reqmap_rel
      (<[stid_helper := (helper1, Some
        (ThreadOwner owner_phase
          (owner_rid, owner_state, (None, None))))]> tl)
      (<[owner_rid := owner_state]> reqmap)).
    { eapply reqmap_rel_insert_true; eauto. }
    replace
      (<[stid_helper := (helper1, Some
        (ThreadOwner owner_phase
          (owner_rid, owner_state,
            (None, Some (rid, arg.1, arg.2)))))]>
        (<[stid_helpee := (helpee1, Some
          (ThreadOwner helpee_phase1
            (rid, InProgress,
              (Some (rid, arg.1, arg.2), helpee_outgoing))))]> tl))
      with
      (<[stid_helper := (helper1, Some
        (ThreadOwner owner_phase
          (owner_rid, owner_state,
            (None, Some (rid, arg.1, arg.2)))))]>
        (<[stid_helpee := (helpee1, Some
          (ThreadOwner helpee_phase1
            (rid, InProgress,
              (Some (rid, arg.1, arg.2), helpee_outgoing))))]>
          (<[stid_helper := (helper1, Some
            (ThreadOwner owner_phase
              (owner_rid, owner_state, (None, None))))]> tl))).
    2: { assert (Hstid : stid_helper ≠ stid_helpee).
         { intros ->. rewrite Hhelper in Hhelpee. discriminate. }
         rewrite (list_insert_commute tl stid_helpee stid_helper) //.
         rewrite list_insert_insert //. }
    eapply reqmap_rel_owner_pend_inprogress; eauto.
    { rewrite list_lookup_insert; first reflexivity.
      eapply lookup_lt_Some; eauto. }
    { rewrite list_lookup_insert_ne; first exact Hhelpee.
      intros ->. rewrite Hhelper in Hhelpee. discriminate. }
  Qed.

  Lemma reqmap_rel_append tl reqmap es :
    reqmap_rel tl reqmap →
    reqmap_rel (tl ++ [(es, None)]) reqmap.
  Proof using.
    intros [Hnodup [[f [Hinj [Hf1 Hf2]]] [Hrel1 Hrel2]]].
    split; first (rewrite requests_app /= app_nil_r; done).
    splits.
    { exists f; splits; first exact Hinj.
      { intros stid. rewrite helper_at_append_none Hf1 //. }
      intros stid stid2 reqid arg Hmap Hhelper.
      rewrite helper_at_append_none in Hhelper.
      destruct (Hf2 stid stid2 reqid arg Hmap Hhelper) as [outgoing Howner].
      exists outgoing. rewrite owner_at_append_none //.
    }
    { intros stid rid st roles Howner.
      rewrite owner_at_append_none in Howner. eapply Hrel1; exact Howner.
    }
    intros rid N arg Hreq.
    destruct (Hrel2 rid N arg Hreq) as [stid [incoming [outgoing Howner]]].
    exists stid, incoming, outgoing. rewrite owner_at_append_none //.
  Qed.

  Definition inner_spawn_pend (arg : Any.t) ktr : itree (lmodE Σ) Any.t :=
    ⇓cris (x <- ⇓sb(CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)))
      (tau;; ⇓smod(∅) (
        'arg : SAny.t <- (arg↓)?;;
        'x1 : thpool <- (cgetU SchI.v_ths);;
        'x2 : nat <- (cgetU SchI.v_tid);;
        r <-
          (match x1 !! x2 with
          | Some (stid, _) =>
              cput SchI.v_ths (<[x2 := (stid, Some arg)]> x1);;;
              Sch.terminate
          | None => triggerUB
          end);;
        Ret (r↑)));;
      ktr x).

  Definition join_pend (arg : Any.t) jtid ktr : itree (lmodE Σ) Any.t :=
    ⇓cris (x <- ⇓sb(CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)))
      (tau;; ⇓smod(∅) (
        'arg : () <- (arg↓)?;;
        x_3 <- iterC (λ _ : (),
          'x_1 : thpool <- cgetU SchI.v_ths;;
          match x_1 !! jtid with
          | Some (_, Some rv) => Ret (inr (Some rv))
          | Some (_, None) =>
              '() : _ <- ccallU SchHdr.yield tt;; Ret (inl ())
          | None => Ret (inr None)
          end
        ) ();;
        Ret (x_3↑)));; ktr x).

  (* Definition helpee_pend_s
      (j : SAny.t) k
      (fspo : option fspec_rel) x_fsp
      : itree (lmodE Σ) Any.t :=
    ⇓cris (tau;; r <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true) (
      HoareCall_epilogue (sp.1 !! (fid SchHdr.yield)) x_fsp (()↑);;;
      ret <- ⇓smod(sp) (𝒴;;; r <- SB.sandbox (msk_pure) (jobs j);; 𝒴;;; Ret r↑);;
      Ret ret
    );; k r). *)

  Definition helpee_pend_t (N : option namespace) (reqid : nat) (arg : SAny.t) k
      : itree (lmodE Σ) Any.t :=
    ⇓cris (tau;; x_ <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true) (
      option_Assume N;;;
      x <- ⇓smod(∅) (𝒴@{N};;; HelpingOn.try_run mn jobs reqid);;
      Ret x
    );; k x_).

  Definition helpee_inprogress_s (N : option namespace) (arg : SAny.t) ktr
      : itree (lmodE Σ) Any.t :=
    ⇓cris (tau;;
      ret <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true) (
        option_Assume N;;;
        ⇓smod(∅) (𝒴@{N};;; ret <- SB.sandbox msk_pure (jobs arg);;
          ret <- match ret with
          | inl arg1 => tau;; ITree.iter (λ arg, 𝒴@{N};;; SB.sandbox msk_pure (jobs arg)) arg1
          | inr ret => Ret ret
          end;;
          𝒴@{N};;; Ret ret));;
      ktr (ret↑)).

  Definition helpee_inprogress_t (N : option namespace) (arg : SAny.t) reqid ktr
      : itree (lmodE Σ) Any.t :=
    ⇓cris (tau;;
      ret <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true) (
        option_Assume N;;;
        ⇓smod(∅) (𝒴@{N};;; ret <- SB.sandbox msk_pure (jobs arg);;
          ret <- match ret with
          | inl arg1 => tau;; ITree.iter (λ arg, 𝒴@{N};;; SB.sandbox msk_pure (jobs arg)) arg1
          | inr ret => Ret ret
          end;;
          trigger (Assume (HelpDone reqid ret));;;
          Ret ret
        ));;
      ktr (ret↑)).

  Definition helper_inprogress_t (N_helper N_helpee : option namespace) (arg : SAny.t) reqid ktr
      : itree (lmodE Σ) Any.t :=
    ⇓cris (tau;;
      ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true) (
        option_Assume N_helpee;;;
        ⇓smod(∅) (𝒴@{N_helpee};;; ret <- SB.sandbox msk_pure (jobs arg);;
          ret <- match ret with
          | inl arg1 =>
              tau;; ITree.iter
                (λ arg, 𝒴@{N_helpee};;; SB.sandbox msk_pure (jobs arg)) arg1
          | inr ret => Ret ret
          end;;
          option_Guarantee N_helpee;;;
          option_Assume N_helper;;;
          trigger (Assume (HelpDone reqid ret))
        ));;;
      ktr (tt↑)).

  Definition owner_prehelp_t (N : option namespace) reqid ktr
      : itree (lmodE Σ) Any.t :=
    ⇓cris (tau;;
      ret <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true) (
        option_Assume N;;;
        ⇓smod(∅) (HelpingOn.prehelp mn N;;;
          HelpingOn.try_run mn jobs reqid));;
      ktr ret).

  Definition owner_prehelp_resume_t (N : option namespace) reqid ktr
      : itree (lmodE Σ) Any.t :=
    ⇓cris (tau;;
      ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true) (
        option_Assume N;;; ⇓smod(∅) 𝒴@{N});;;
      'again : bool <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true) (
        ⇓smod(∅) (trigger (Choose bool)));;
      'lr : unit + unit <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true) (
        ⇓smod(∅) (
          if again then
            'selected : bool <- trigger (Choose bool);;
            (if selected then
               trigger (Call (Helping.help mn) N↑)
             else tau;; Ret tt↑);;;
            Ret (inl () : unit + unit)
          else Ret (inr ())));;
      ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true) (
        ⇓smod(∅) (
          match lr with
          | inl l => tau;; ITree.iter (HelpingOn.prehelp_step mn N) l
          | inr r => Ret r
          end));;;
      ret <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true) (
        ⇓smod(∅) (HelpingOn.try_run mn jobs reqid));;
      ktr ret).

  Definition owner_prehelp_loop_t (N : option namespace) reqid ktr
      : itree (lmodE Σ) Any.t :=
    ⇓cris (tau;;
      ret <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true) (
        ⇓smod(∅) (tau;; HelpingOn.prehelp mn N;;;
          HelpingOn.try_run mn jobs reqid));;
      ktr ret).

  Definition owner_prehelp_help_t (N : option namespace) reqid ktr
      : itree (lmodE Σ) Any.t :=
    ⇓cris (
      ret <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true) (
        ⇓smod(∅) (trigger (Call (Helping.help mn) N↑);;;
          tau;; HelpingOn.prehelp mn N;;;
          HelpingOn.try_run mn jobs reqid));;
      ktr ret).

  Lemma owner_prehelp_loop_t_unfold N reqid ktr :
    owner_prehelp_loop_t N reqid ktr =
    ⇓cris (tau;;
      ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
        (⇓smod(∅) (tau;; HelpingOn.prehelp mn N));;;
      oret <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
        (⇓smod(∅) (trigger (Choose (option SAny.t))));;
      ret <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
        (⇓smod(∅) (
          match oret with
          | None =>
              N' <- trigger (Choose (option namespace));;
              arg <- trigger (Choose SAny.t);;
              trigger (Guarantee (HelpPend reqid N' arg));;;
              ret <- ITree.iter
                (λ arg, 𝒴@{N'};;; SB.sandbox msk_pure (jobs arg))
                arg;;
              trigger (Assume (HelpDone reqid ret));;;
              Ret ret↑
          | Some ret =>
              trigger (Guarantee (HelpDone reqid ret));;;
              Ret ret↑
          end));;
      ktr ret).
  Proof using.
    rewrite /owner_prehelp_loop_t /HelpingOn.try_run.
    rewrite !SRed.tau !SBRed.tau !interpV_tau !bind_tau.
    rewrite !SRed.bind !SBRed.bind !bind_bind.
    reflexivity.
  Qed.

  Definition helpee_done_s (N : option namespace) (ret : SAny.t) ktr
      : itree (lmodE Σ) Any.t :=
    ⇓cris (tau;;
      x_ <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
        (⇓smod(∅) (option_Assume N;;; 𝒴@{N});;; Ret ret↑);;
      ktr x_).

  Definition helpee_done_owned_s
      (N : option namespace) (ret : SAny.t) ktr
      : itree (lmodE Σ) Any.t :=
    ⇓cris (
      x_ <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
        (⇓smod(∅) (𝒴@{N};;; Ret ret↑));;
      ktr x_).

  Definition yield_namespace_step (N : option namespace) :
      itree crisE unit :=
    b <- trigger (Choose (option bool));;
    match b with
    | None => Ret tt
    | Some false => 𝒴@{N}
    | Some true =>
        option_Guarantee N;;;
        trigger (Call (fn_name SchHdr.yield) tt↑);;;
        option_Assume N;;;
        𝒴@{N}
    end.

  Definition helpee_inprogress_owned_s
      (N : option namespace) (arg : SAny.t) ktr
      : itree (lmodE Σ) Any.t :=
    ⇓cris (
      ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
        (⇓smod(∅) 𝒴@{N});;;
      ret <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true) (
        ⇓smod(∅) (
          ret <- SB.sandbox msk_pure (jobs arg);;
          match ret with
          | inl arg1 => tau;; ITree.iter
              (λ arg, (tau;; yield_namespace_step N);;;
                SB.sandbox msk_pure (jobs arg)) arg1
          | inr ret => Ret ret
          end));;
      ret <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true) (
        ⇓smod(∅) ((tau;; yield_namespace_step N);;; Ret ret↑));;
      ktr ret).

  Definition helpee_inprogress_resume_s
      (N : option namespace) (arg : SAny.t) ktr
      : itree (lmodE Σ) Any.t :=
    ⇓cris (
      tau;;
      ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true) (
        r <- Ret tt↑;;
        ⇓smod(∅) (Ret r;;; option_Assume N;;; 𝒴@{N}));;;
      ret <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true) (
        ⇓smod(∅) (
          lr <- SB.sandbox msk_pure (jobs arg);;
          match lr with
          | inl arg1 => tau;; ITree.iter
              (λ arg, (tau;; yield_namespace_step N);;;
                SB.sandbox msk_pure (jobs arg)) arg1
          | inr ret => Ret ret
          end));;
      ret <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true) (
        ⇓smod(∅) ((tau;; yield_namespace_step N);;; Ret ret↑));;
      ktr ret).

  Lemma helpee_inprogress_resume_s_eq N arg ktr :
    helpee_inprogress_resume_s N arg ktr =
      helpee_inprogress_s N arg ktr.
  Proof using.
    rewrite /helpee_inprogress_resume_s.
    etrans; first hnorm_itr.
    symmetry. rewrite /helpee_inprogress_s.
    rewrite {2 3}yield_namespace_unfold. symmetry.
    rewrite ?SRed.bind ?SBRed.bind ?interpV_bind ?bind_bind.
    rewrite ?SRed.bind ?SBRed.bind ?bind_bind.
    rewrite ?SRed.ret ?SBRed.ret ?interpV_ret ?bind_ret_l.
    rewrite SRed.bind option_Assume_sred SBRed.bind.
    rewrite bind_bind.
    symmetry; etrans; first hnorm_itr; symmetry.
    f_equal. f_equal. f_equal. f_equal.
    extensionality u. destruct u. f_equal.
    extensionality u. destruct u. f_equal.
    extensionality lr. destruct lr as [l|ret].
    all: rewrite SRed.bind SBRed.bind.
    all: rewrite ?SRed.ret ?SBRed.ret ?bind_ret_l.
    all: (etrans; first hnorm_itr).
    all: (symmetry; etrans; first hnorm_itr).
    all: f_equal.
    all: f_equal.
    - rewrite bind_bind. f_equal. extensionality a.
      etrans; first hnorm_itr.
      symmetry; etrans; first hnorm_itr.
      f_equal. f_equal.
      rewrite SRed.bind SBRed.bind.
      rewrite SRed.bind SBRed.bind.
      rewrite !SRed.bind !SBRed.bind.
      rewrite !SRed.ret !SBRed.ret.
      rewrite !bind_bind !bind_ret_l.
      reflexivity.
    - rewrite SRed.bind SBRed.bind.
      rewrite SRed.bind SBRed.bind.
      rewrite !SRed.bind !SBRed.bind.
      rewrite !SRed.ret !SBRed.ret.
      rewrite !bind_bind !bind_ret_l.
      reflexivity.
  Qed.

  Definition prehelp_step_normal
      (N : option namespace) (_ : unit) : itree crisE (unit + unit) :=
    (tau;; yield_namespace_step N);;;
    'again : bool <- trigger (Choose bool);;
    if again then
      'selected : bool <- trigger (Choose bool);;
      (if selected then
         trigger (Call (Helping.help mn) N↑)
       else tau;; Ret tt↑);;;
      Ret (inl ())
    else Ret (inr ()).

  Lemma prehelp_step_unfold (N : option namespace) u :
    HelpingOn.prehelp_step mn N u = prehelp_step_normal N u.
  Proof using.
    rewrite /HelpingOn.prehelp_step /prehelp_step_normal.
    rewrite yield_namespace_unfold.
    rewrite /yield_namespace_step.
    apply bind_extk. intros [].
    apply bind_extk. intros again.
    destruct again; last reflexivity.
    apply bind_extk. intros selected.
	    destruct selected; last reflexivity.
	    apply bind_extk. intros r.
	    reflexivity.
  Qed.

  Lemma prehelp_step_unfold_fun (N : option namespace) :
    HelpingOn.prehelp_step mn N = prehelp_step_normal N.
  Proof using.
    apply functional_extensionality. apply prehelp_step_unfold.
  Qed.

  Definition owner_prehelp_loop_normal_t
      (N : option namespace) reqid ktr : itree crisE Any.t :=
    tau;;
    ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
      (⇓smod(∅) (tau;; ITree.iter (prehelp_step_normal N) ()));;;
    oret <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
      (⇓smod(∅) (trigger (Choose (option SAny.t))));;
    ret <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
      (⇓smod(∅) (
        match oret with
        | None =>
            N' <- trigger (Choose (option namespace));;
            arg <- trigger (Choose SAny.t);;
            trigger (Guarantee (HelpPend reqid N' arg));;;
            ret <- ITree.iter
              (λ arg, 𝒴@{N'};;; SB.sandbox msk_pure (jobs arg))
              arg;;
            trigger (Assume (HelpDone reqid ret));;;
            Ret ret↑
        | Some ret =>
            trigger (Guarantee (HelpDone reqid ret));;;
            Ret ret↑
        end));;
    ktr ret.

  Lemma owner_prehelp_loop_normal_t_eq N reqid ktr :
    ⇓cris (owner_prehelp_loop_normal_t N reqid ktr) =
      owner_prehelp_loop_t N reqid ktr.
  Proof using.
    rewrite owner_prehelp_loop_t_unfold /owner_prehelp_loop_normal_t.
    f_equal.
    change (HelpingOn.prehelp mn N) with
      (ITree.iter (HelpingOn.prehelp_step mn N) ()).
    rewrite prehelp_step_unfold_fun /prehelp_step_normal
      /yield_namespace_step.
    reflexivity.
  Qed.

  Lemma helpee_done_owned_s_unfold
      (N : option namespace) (ret : SAny.t) ktr :
    helpee_done_owned_s N ret ktr =
    ⇓cris (tau;;
      x_ <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
        (⇓smod(∅) (yield_namespace_step N;;; Ret ret↑));;
      ktr x_).
  Proof using.
    rewrite /helpee_done_owned_s yield_namespace_unfold
      /yield_namespace_step.
    rewrite !SRed.bind !SBRed.bind !interpV_bind !bind_bind.
    rewrite (SRed.tau ∅) SBRed.tau interpV_tau bind_tau.
    rewrite ?SRed.bind ?SBRed.bind ?interpV_bind ?bind_bind.
    rewrite ?SRed.ret ?SBRed.ret ?interpV_ret ?bind_ret_l.
    rewrite interpV_tau !interpV_bind.
    apply tau_ext.
    apply bind_extk. intros r.
    rewrite interpV_bind.
    reflexivity.
  Qed.

  Lemma interp_sandbox_yield_namespace_unfold
      (N : option namespace) {R}
      (k : unit → itree crisE R) :
    ⇓cris (x <-
      ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
        (⇓smod(∅) 𝒴@{N});;
      k x) =
    tau;; ⇓cris (x <-
      ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
        (⇓smod(∅) (yield_namespace_step N));;
      k x).
  Proof using.
    rewrite yield_namespace_unfold /yield_namespace_step.
    rewrite (SRed.tau ∅) SBRed.tau bind_tau interpV_tau.
    reflexivity.
  Qed.

  Lemma interp_sandbox_yield_namespace_bind
      (N : option namespace) {A R}
      (itr : itree crisE A) (k : A → itree crisE R) :
    ⇓cris (
      ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
        (⇓smod(∅) 𝒴@{N});;;
      x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
        (⇓smod(∅) itr);;
      k x) =
    tau;; ⇓cris (
      x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
        (⇓smod(∅) (yield_namespace_step N;;; itr));;
      k x).
  Proof using.
    rewrite yield_namespace_unfold /yield_namespace_step.
    rewrite !SRed.bind !SBRed.bind !interpV_bind !bind_bind.
    rewrite SRed.tau SBRed.tau interpV_tau bind_tau.
    rewrite ?SRed.bind ?SBRed.bind ?interpV_bind ?bind_bind.
    reflexivity.
  Qed.

  Lemma helpee_done_owned_s_after_assume
      (N : option namespace) (ret : SAny.t) ktr :
    helpee_done_owned_s N ret ktr =
    ⇓cris (
      ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
        (⇓smod(∅) 𝒴@{N});;;
      x_ <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true) (Ret ret↑);;
      ktr x_).
  Proof using.
    rewrite helpee_done_owned_s_unfold interpV_tau.
    rewrite SRed.bind SRed.ret SBRed.bind SBRed.ret !bind_bind !bind_ret_l.
    symmetry. apply interp_sandbox_yield_namespace_unfold.
  Qed.

  Inductive owner_helping_view
      (reqid : nat) (N : option namespace)
      (ktr : Any.t → itree crisE Any.t) :
      help_state → option help_payload →
      itree (lmodE Σ) Any.t → itree (lmodE Σ) Any.t → Prop :=
  | owner_helping_pend arg :
      owner_helping_view reqid N ktr
        (Pend N arg) None
        (helpee_inprogress_s N arg ktr)
        (helpee_inprogress_owned_s N arg ktr)
  | owner_helping_inprogress arg :
      owner_helping_view reqid N ktr
        InProgress (Some (reqid, arg, N))
        (helpee_inprogress_s N arg ktr)
        (helpee_inprogress_owned_s N arg ktr)
  | owner_helping_done ret :
      owner_helping_view reqid N ktr
        (Done ret) None
        (helpee_done_s N ret ktr)
        (helpee_done_owned_s N ret ktr).

  Definition owner_helping_job_itr (N : option namespace) (arg : SAny.t) :
      itree crisE SAny.t :=
    ret <- SB.sandbox msk_pure (jobs arg);;
    match ret with
    | inl arg1 => tau;; ITree.iter
        (λ arg, (tau;; yield_namespace_step N);;;
          SB.sandbox msk_pure (jobs arg)) arg1
    | inr ret => Ret ret
    end.

  Definition owner_helping_job_k (N : option namespace)
      (ktr : Any.t → itree crisE Any.t) (ret : SAny.t) :
      itree crisE Any.t :=
    x <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
      (⇓smod(∅) ((tau;; yield_namespace_step N);;; Ret ret↑));;
    ktr x.

  Inductive owner_helping_tail_view
      (reqid : nat) (N : option namespace)
      (ktr : Any.t → itree crisE Any.t) :
      help_state → option help_payload →
      ∀ A, itree crisE A → (A → itree crisE Any.t) → Prop :=
  | owner_helping_tail_pend arg :
      owner_helping_tail_view reqid N ktr
        (Pend N arg) None SAny.t
        (owner_helping_job_itr N arg) (owner_helping_job_k N ktr)
  | owner_helping_tail_inprogress arg :
      owner_helping_tail_view reqid N ktr
        InProgress (Some (reqid, arg, N)) SAny.t
        (owner_helping_job_itr N arg) (owner_helping_job_k N ktr)
  | owner_helping_tail_done ret :
      owner_helping_tail_view reqid N ktr
        (Done ret) None Any.t (Ret ret↑) ktr.

  Lemma owner_helping_view_owned_unfold reqid N ktr st incoming
      itr_s_before itr_s_owned :
    owner_helping_view reqid N ktr st incoming
      itr_s_before itr_s_owned →
    ∃ (A : Type) (itr : itree crisE A)
      (k_owned : A → itree crisE Any.t),
      itr_s_owned = ⇓cris (tau;;
        x <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
          (⇓smod(∅) (yield_namespace_step N;;; itr));;
        k_owned x) ∧
      owner_helping_tail_view reqid N ktr st incoming
        A itr k_owned.
  Proof using.
    intros Hview. inv Hview.
    - do 3 eexists. split.
      + rewrite interpV_tau /helpee_inprogress_owned_s
          /owner_helping_job_itr /owner_helping_job_k.
        apply interp_sandbox_yield_namespace_bind.
      + apply owner_helping_tail_pend.
    - do 3 eexists. split.
      + rewrite interpV_tau /helpee_inprogress_owned_s
          /owner_helping_job_itr /owner_helping_job_k.
        apply interp_sandbox_yield_namespace_bind.
      + apply owner_helping_tail_inprogress.
    - do 3 eexists. split.
      + rewrite helpee_done_owned_s_unfold. reflexivity.
      + apply owner_helping_tail_done.
  Qed.

  Lemma owner_helping_view_unfold reqid N ktr st incoming
      itr_s_before itr_s_owned :
    owner_helping_view reqid N ktr st incoming
      itr_s_before itr_s_owned →
    ∃ (A : Type) (itr : itree crisE A)
      (k_owned : A → itree crisE Any.t),
      itr_s_before = ⇓cris (tau;;
        x <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true) (
          option_Assume N;;;
          ⇓smod(∅) (𝒴@{N};;; itr));;
        k_owned x) ∧
      itr_s_owned = ⇓cris (tau;;
        x <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
          (⇓smod(∅) (yield_namespace_step N;;; itr));;
        k_owned x) ∧
      owner_helping_tail_view reqid N ktr st incoming
        A itr k_owned.
  Proof using.
    intros Hview. inv Hview.
    - exists SAny.t, (owner_helping_job_itr N arg),
        (owner_helping_job_k N ktr). splits.
      + symmetry. etrans; last apply helpee_inprogress_resume_s_eq.
        rewrite /owner_helping_job_itr /owner_helping_job_k
          /helpee_inprogress_resume_s.
        rewrite ?SRed.bind ?SBRed.bind ?bind_bind.
        rewrite ?SBRed.ret ?bind_ret_l.
        rewrite ?SRed.bind ?SBRed.bind ?bind_bind.
        rewrite option_Assume_sred.
        reflexivity.
      + rewrite interpV_tau /helpee_inprogress_owned_s
          /owner_helping_job_itr /owner_helping_job_k.
        apply interp_sandbox_yield_namespace_bind.
      + apply owner_helping_tail_pend.
    - exists SAny.t, (owner_helping_job_itr N arg),
        (owner_helping_job_k N ktr). splits.
      + symmetry. etrans; last apply helpee_inprogress_resume_s_eq.
        rewrite /owner_helping_job_itr /owner_helping_job_k
          /helpee_inprogress_resume_s.
        rewrite ?SRed.bind ?SBRed.bind ?bind_bind.
        rewrite ?SBRed.ret ?bind_ret_l.
        rewrite ?SRed.bind ?SBRed.bind ?bind_bind.
        rewrite option_Assume_sred.
        reflexivity.
      + rewrite interpV_tau /helpee_inprogress_owned_s
          /owner_helping_job_itr /owner_helping_job_k.
        apply interp_sandbox_yield_namespace_bind.
      + apply owner_helping_tail_inprogress.
    - exists Any.t, (Ret ret↑), ktr. splits.
      + rewrite /helpee_done_s.
        rewrite ?SRed.bind ?SBRed.bind ?bind_bind.
        rewrite ?SRed.ret ?SBRed.ret ?bind_ret_l.
        rewrite option_Assume_sred.
        reflexivity.
      + rewrite helpee_done_owned_s_unfold. reflexivity.
      + apply owner_helping_tail_done.
  Qed.

  Inductive help_rel
    : itree (lmodE Σ) Any.t →
      itree (lmodE Σ) Any.t →
      option thread_role →
      Prop :=
  | help_rel_ret ret : help_rel (Ret ret) (Ret ret) None
  | help_rel_eq itr_s itr_t ktr_s ktr_t itr msk :
      itr_s = ⇓cris (x <- SB.sandbox msk itr;; ktr_s x) →
      itr_t = ⇓cris (x <- SB.sandbox msk itr;; ktr_t x) →
      msk_ctx msk →
      (∀ ret, itr ≠ Ret ret) →
      (∀ (ret : Any.t), help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) None) →
      help_rel itr_s itr_t None
  | help_rel_job_loop arg N rid itr_s itr_t ktr_s ktr_t :
      itr_s = helpee_inprogress_s N arg ktr_s →
      itr_t = helpee_inprogress_t N arg rid ktr_t  →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) None) →
      help_rel itr_s itr_t (Some (ThreadOwner OwnerActive
        (rid, InProgress, (None, None))))
  | help_rel_helpee_inprogress arg jobarg N rid itr_s itr_t ktr_s ktr_t :
      itr_s = helpee_inprogress_s N arg ktr_s →
      itr_t = helpee_pend_t N rid jobarg ktr_t →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) None) →
      help_rel itr_s itr_t (Some (ThreadOwner OwnerActive
        (rid, InProgress, (Some (rid, arg, N), None))))
  | help_rel_helper_inprogress arg N_helper N_helpee rid itr_s itr_t ktr_s ktr_t :
      itr_s = (⇓cris (tau;;
        x_ <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
          (⇓smod(∅) (option_Assume N_helper;;; 𝒴@{N_helper};;; Ret tt↑));;
        ktr_s x_)) →
      itr_t = helper_inprogress_t N_helper N_helpee arg rid ktr_t →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) None) →
      help_rel itr_s itr_t
        (Some (ThreadHelper (rid, (arg, N_helpee))))
  | help_rel_owner_helper_inprogress
      arg N rid itr_s itr_t ktr_s ktr_t :
      itr_s = helpee_inprogress_s N arg ktr_s →
      itr_t = helper_inprogress_t N N arg rid ktr_t →
      (∀ ret itr_s',
        itr_s' = helpee_done_owned_s N ret ktr_s →
        help_rel itr_s' (⇓cris (ktr_t (tt↑)))
          (Some (ThreadOwner OwnerPrehelpResume
            (rid, Done ret, (None, None))))) →
      help_rel itr_s itr_t
        (Some (ThreadOwner OwnerPrehelpResume
          (rid, InProgress, (None, None))))
  | help_rel_owner_foreign_helper_inprogress
      owner_rid owner_state owner_incoming owner_N owner_ktr
      help_rid help_arg help_N itr_s itr_s_owned itr_t ktr_t :
      help_rid ≠ owner_rid →
      owner_helping_view owner_rid owner_N owner_ktr
        owner_state owner_incoming itr_s itr_s_owned →
      itr_t = helper_inprogress_t
        owner_N help_N help_arg help_rid ktr_t →
      (∀ owner_state' owner_incoming' itr_s' itr_s_owned',
        owner_helping_view owner_rid owner_N owner_ktr
          owner_state' owner_incoming' itr_s' itr_s_owned' →
        help_rel itr_s_owned' (⇓cris (ktr_t (tt↑)))
          (Some (ThreadOwner OwnerPrehelp
            (owner_rid, owner_state', (owner_incoming', None))))) →
      help_rel itr_s itr_t
        (Some (ThreadOwner OwnerPrehelpResume
          (owner_rid, owner_state,
            (owner_incoming, Some (help_rid, help_arg, help_N)))))
  | help_rel_helpee_done N rid arg itr_s itr_t ktr_s ktr_t ret :
      itr_t = helpee_pend_t N rid arg ktr_t →
      itr_s = (
        ⇓cris (tau;;
          x_ <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
            (⇓smod(∅) (option_Assume N;;; 𝒴@{N});;;
            Ret ret↑);;
          ktr_s x_)) →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) None) →
      help_rel itr_s itr_t (Some (ThreadOwner OwnerActive
        (rid, Done ret, (None, None))))
  | help_rel_helpee_pend N reqid arg itr_s itr_t k_s k_t :
      itr_s = helpee_inprogress_s N arg k_s →
      itr_t = helpee_pend_t N reqid arg k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) None) →
      help_rel itr_s itr_t (Some (ThreadOwner OwnerActive
        (reqid, Pend N arg, (None, None))))
  | help_rel_owner_prehelp N reqid arg itr_s itr_t k_s k_t :
      itr_s = helpee_inprogress_s N arg k_s →
      itr_t = owner_prehelp_t N reqid k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) None) →
      help_rel itr_s itr_t (Some (ThreadOwner OwnerPrehelp
        (reqid, Pend N arg, (None, None))))
  | help_rel_owner_prehelp_resume N reqid arg itr_s itr_t k_s k_t :
      itr_s = helpee_inprogress_s N arg k_s →
      itr_t = owner_prehelp_resume_t N reqid k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) None) →
      help_rel itr_s itr_t (Some (ThreadOwner OwnerPrehelpResume
        (reqid, Pend N arg, (None, None))))
  | help_rel_owner_prehelp_resume_inprogress
      N reqid arg itr_s itr_t k_s k_t :
      itr_s = helpee_inprogress_s N arg k_s →
      itr_t = owner_prehelp_resume_t N reqid k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) None) →
      help_rel itr_s itr_t (Some (ThreadOwner OwnerPrehelpResume
        (reqid, InProgress, (Some (reqid, arg, N), None))))
  | help_rel_owner_prehelp_resume_done
      N reqid itr_s itr_t k_s k_t ret :
      itr_s = helpee_done_s N ret k_s →
      itr_t = owner_prehelp_resume_t N reqid k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) None) →
      help_rel itr_s itr_t (Some (ThreadOwner OwnerPrehelpResume
        (reqid, Done ret, (None, None))))
  | help_rel_owner_prehelp_loop N reqid arg itr_s itr_t k_s k_t :
      False →
      itr_s = helpee_inprogress_s N arg k_s →
      itr_t = owner_prehelp_loop_t N reqid k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) None) →
      help_rel itr_s itr_t (Some (ThreadOwner OwnerPrehelpResume
        (reqid, Pend N arg, (None, None))))
  | help_rel_owner_prehelp_loop_inprogress
      N reqid arg itr_s itr_t k_s k_t :
      False →
      itr_s = helpee_inprogress_s N arg k_s →
      itr_t = owner_prehelp_loop_t N reqid k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) None) →
      help_rel itr_s itr_t (Some (ThreadOwner OwnerPrehelpResume
        (reqid, InProgress, (Some (reqid, arg, N), None))))
  | help_rel_owner_prehelp_loop_done
      N reqid itr_s itr_t k_s k_t ret :
      False →
      itr_s = helpee_done_s N ret k_s →
      itr_t = owner_prehelp_loop_t N reqid k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) None) →
      help_rel itr_s itr_t (Some (ThreadOwner OwnerPrehelpResume
        (reqid, Done ret, (None, None))))
  | help_rel_owner_prehelp_loop_done_owned
      N reqid itr_s itr_t k_s k_t ret :
      itr_s = helpee_done_owned_s N ret k_s →
      itr_t = owner_prehelp_loop_t N reqid k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) None) →
      help_rel itr_s itr_t (Some (ThreadOwner OwnerPrehelpResume
        (reqid, Done ret, (None, None))))
  | help_rel_owner_prehelp_loop_owned
      reqid N k_s owner_state owner_incoming
      itr_s_before itr_s itr_t k_t :
      owner_helping_view reqid N k_s owner_state owner_incoming
        itr_s_before itr_s →
      itr_t = owner_prehelp_loop_t N reqid k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) None) →
      help_rel itr_s itr_t
        (Some (ThreadOwner OwnerPrehelp
          (reqid, owner_state, (owner_incoming, None))))
  | help_rel_owner_prehelp_help_owned
      reqid N k_s owner_state owner_incoming
      itr_s_before itr_s_owned (itr_s : itree (lmodE Σ) Any.t) itr_t k_t :
      owner_helping_view reqid N k_s owner_state owner_incoming
        itr_s_before itr_s_owned →
      itr_s_owned = itr_s →
      itr_t = owner_prehelp_help_t N reqid k_t →
      (∀ ret, help_rel (⇓cris (k_s ret)) (⇓cris (k_t ret)) None) →
      help_rel itr_s itr_t
        (Some (ThreadOwner OwnerPrehelp
          (reqid, owner_state, (owner_incoming, None))))
  | help_rel_call itr_s itr_t ktr_t ktr_s ctx rs_s rs_t fn arg :
      funid fn ∈ dom (Mod.fnsems (HelpingOn.t mn jobs)) ∪ dom (Mod.fnsems SchI.t) →
      Mod.wf ((HelpingOn.t mn jobs ★ CFilter.filter msk SchI.t) ★ ctx) →
      itr_s = bd <- (prog_s ctx rs_s fn)?;; x <- bd arg;; ⇓cris (ktr_s x) →
      itr_t = bd <- (prog_t ctx rs_t fn)?;; x <- bd arg;; ⇓cris (ktr_t x) →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) None) →
      help_rel itr_s itr_t None
  | help_rel_inner_spawn itr_s itr_t (arg : Any.t) ktr_s ktr_t :
      itr_t = inner_spawn_pend arg ktr_t →
      itr_s = inner_spawn_pend arg ktr_s →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) None) →
      help_rel itr_s itr_t None
  | help_rel_join itr_s itr_t (arg : Any.t) ktr_s ktr_t tid :
      itr_t = join_pend arg tid ktr_t →
      itr_s = join_pend arg tid ktr_s →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) None) →
      help_rel itr_s itr_t None
  | help_rel_terminate itr_s itr_t ktr_s ktr_t :
      itr_s =
        (⇓cris (x <- ⇓sb(CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)))
          (⇓smod(∅) (x_ <- Sch.terminate;; Ret x_↑));; ktr_s x)) →
      itr_t =
        (⇓cris (x <- ⇓sb(CFilter.msk_filter_out msk (msk_real (msk_scp SchI.scopes msk_true)))
          (⇓smod(∅) (x_ <- Sch.terminate;; Ret x_↑));; ktr_t x)) →
      (∀ ret, help_rel (⇓cris (ktr_s ret)) (⇓cris (ktr_t ret)) None) →
      help_rel itr_s itr_t None.

  Inductive helpee_pending_view
      (N : option namespace) (reqid : nat) (arg : SAny.t)
      (itr_s itr_t : itree (lmodE Σ) Any.t) :
      option help_payload → owner_phase → Prop :=
  | helpee_pending_runnable outgoing phase k_s :
      phase ≠ OwnerPrehelp →
      itr_s = helpee_inprogress_s N arg k_s →
      (∀ arg' itr_s',
        itr_s' = helpee_inprogress_s N arg' k_s →
        help_rel itr_s' itr_t
          (Some (ThreadOwner phase
            (reqid, InProgress, (Some (reqid, arg', N), outgoing))))) →
      (∀ ret itr_s',
        itr_s' = helpee_done_s N ret k_s →
        help_rel itr_s' itr_t
          (Some (ThreadOwner phase
            (reqid, Done ret, (None, outgoing))))) →
      helpee_pending_view N reqid arg itr_s itr_t outgoing phase
  | helpee_pending_current k_s :
      itr_s = helpee_inprogress_s N arg k_s →
      helpee_pending_view N reqid arg itr_s itr_t None OwnerPrehelp
  | helpee_pending_current_owned k_s :
      itr_s = helpee_inprogress_owned_s N arg k_s →
      helpee_pending_view N reqid arg itr_s itr_t None OwnerPrehelp
  | helpee_pending_current_help :
      helpee_pending_view N reqid arg itr_s itr_t None OwnerPrehelp.

  Lemma help_rel_helpee_pending_steps
      phase N reqid arg incoming outgoing itr_s itr_t :
    help_rel itr_s itr_t
      (Some (ThreadOwner phase
        (reqid, Pend N arg, (incoming, outgoing)))) →
    incoming = None ∧
      helpee_pending_view N reqid arg itr_s itr_t outgoing phase.
  Proof using.
    intros Hrel. inv Hrel.
    - match goal with
      | Hview : owner_helping_view _ _ _ (Pend _ _) _ _ _ |- _ =>
          inv Hview
      end.
      split; first reflexivity.
      eapply helpee_pending_runnable.
      + discriminate.
      + reflexivity.
      + intros arg' itr_s' ->.
        eapply help_rel_owner_foreign_helper_inprogress; eauto.
        eapply owner_helping_inprogress.
      + intros ret itr_s' ->.
        eapply help_rel_owner_foreign_helper_inprogress; eauto.
        eapply owner_helping_done.
    - split; first reflexivity.
      eapply helpee_pending_runnable; eauto.
      + intros arg' itr_s' ->.
        eapply help_rel_helpee_inprogress; eauto.
      + intros ret itr_s' ->.
        eapply help_rel_helpee_done; eauto.
    - split; first reflexivity.
      eapply helpee_pending_current; eauto.
    - split; first reflexivity.
      eapply helpee_pending_runnable; eauto.
      + intros arg' itr_s' ->.
        eapply help_rel_owner_prehelp_resume_inprogress; eauto.
      + intros ret itr_s' ->.
        eapply help_rel_owner_prehelp_resume_done; eauto.
    - contradiction.
    - match goal with
      | Hview : owner_helping_view _ _ _ (Pend _ _) _ _ _ |- _ =>
          inv Hview
      end.
      split; first reflexivity.
      eapply helpee_pending_current_owned; eauto.
    - match goal with
      | Hview : owner_helping_view _ _ _ (Pend _ _) _ _ _ |- _ =>
          inv Hview
      end.
      split; first reflexivity.
      apply helpee_pending_current_help.
  Qed.

  Inductive helpee_incoming_view
      (N : option namespace) (reqid : nat) (arg : SAny.t)
      (itr_s itr_t : itree (lmodE Σ) Any.t) :
      option help_payload → owner_phase → Prop :=
  | helpee_incoming_runnable outgoing phase k_s :
      phase ≠ OwnerPrehelp →
      itr_s = helpee_inprogress_s N arg k_s →
      (∀ arg' itr_s',
        itr_s' = helpee_inprogress_s N arg' k_s →
        help_rel itr_s' itr_t
          (Some (ThreadOwner phase
            (reqid, InProgress, (Some (reqid, arg', N), outgoing))))) →
      (∀ ret itr_s',
        itr_s' = helpee_done_s N ret k_s →
        help_rel itr_s' itr_t
          (Some (ThreadOwner phase
            (reqid, Done ret, (None, outgoing))))) →
      helpee_incoming_view N reqid arg itr_s itr_t outgoing phase
  | helpee_incoming_current_owned k_s :
      itr_s = helpee_inprogress_owned_s N arg k_s →
      helpee_incoming_view N reqid arg itr_s itr_t None OwnerPrehelp
  | helpee_incoming_current_help :
      helpee_incoming_view N reqid arg itr_s itr_t None OwnerPrehelp.

  Lemma help_rel_helpee_incoming_steps
      phase N reqid arg outgoing itr_s itr_t :
    help_rel itr_s itr_t
      (Some (ThreadOwner phase
        (reqid, InProgress, (Some (reqid, arg, N), outgoing)))) →
    helpee_incoming_view N reqid arg itr_s itr_t outgoing phase.
  Proof using.
    intros Hrel. inv Hrel.
    - eapply helpee_incoming_runnable; eauto.
      + intros arg' itr_s' ->.
        eapply help_rel_helpee_inprogress; eauto.
      + intros ret itr_s' ->.
        eapply help_rel_helpee_done; eauto.
    - match goal with
      | Hview : owner_helping_view _ _ _ InProgress _ _ _ |- _ =>
          inv Hview
      end.
      eapply helpee_incoming_runnable.
      + discriminate.
      + reflexivity.
      + intros arg' itr_s' ->.
        eapply help_rel_owner_foreign_helper_inprogress; eauto.
        eapply owner_helping_inprogress.
      + intros ret itr_s' ->.
        eapply help_rel_owner_foreign_helper_inprogress; eauto.
        eapply owner_helping_done.
    -
      eapply helpee_incoming_runnable; eauto.
      + intros arg' itr_s' ->.
        eapply help_rel_owner_prehelp_resume_inprogress; eauto.
      + intros ret itr_s' ->.
        eapply help_rel_owner_prehelp_resume_done; eauto.
    - contradiction.
    - match goal with
      | Hview : owner_helping_view _ _ _ InProgress _ _ _ |- _ =>
          inv Hview
      end.
      eapply helpee_incoming_current_owned; eauto.
    - match goal with
      | Hview : owner_helping_view _ _ _ InProgress _ _ _ |- _ =>
          inv Hview
      end.
      apply helpee_incoming_current_help.
  Qed.


  Lemma gsim_Yield_tgt (Priv : iProp Σ) (N : option namespace)
      r g RR p_s p_t tid_s tid_t tp_s tp_t
      scp (k_s k_t : itree crisE _) ctx st_ctx rs_t rs_s
      (ths : list (nat * option SAny.t))
      (mtid_s mtid_t : nat)
      (res_t res_s : Σ) :
    Mod.wf (mod_src ★ ctx) →
    Mod.wf (mod_tgt ★ ctx) →
    let st_src (ths : list (nat * option SAny.t)) (mtid_s : nat) :=
      (union_with uwnd
        {[SchI.v_ths # ths↑; SchI.v_tid # mtid_s↑]}
          st_ctx) in
    let st_tgt (ths : list (nat * option SAny.t)) (mtid_t : nat) :=
      (union_with uwnd
        {[SchI.v_ths # ths↑; SchI.v_tid # mtid_t↑]}
        st_ctx) in
    map_Forall (const is_Some) (st_src ths mtid_s) →
    map_Forall (const is_Some) (st_tgt ths mtid_t) →
    ✓ res_s →
    (Own res_s ⊢ |==> Own res_t ∗ Priv) →
    tp_s !! tid_s =
      Some (⇓cris ((⇓sb(msk_scp scp msk_true) (⇓smod(∅) (𝒴@{N})));;; k_s)) →
    tp_t !! tid_t =
      Some (⇓cris ((⇓sb(msk_scp scp msk_true) (⇓smod(∅) (𝒴@{N})));;; k_t)) →
    gpaco7 _gsim (cpn7 _gsim) r g (lstateT Σ * Any.t)%type
      (lstateT Σ * Any.t)%type RR smj_top smj_top
      (LModTr.interp_stateE Any.t
        (iterV (LModTr.handle_callE (prog_s ctx rs_s))
          (tid_s, <[tid_s:=⇓cris (
            ⇓sb(msk_scp scp msk_true) (⇓smod(∅) 𝒴@{N});;; k_s)]> tp_s))
        (st_src ths mtid_s, res_s))
      (LModTr.interp_stateE Any.t
        (iterV (LModTr.handle_callE (prog_t ctx rs_t))
          (tid_t, <[tid_t:=⇓cris k_t]> tp_t))
        (st_tgt ths mtid_t, res_t)) →
    (ths.*1 !! mtid_s = Some tid_s →
      ths.*1 !! mtid_t = Some tid_t ∧
      ∀ mtid_t1 stid_t1, ths.*1 !! mtid_t1 = Some stid_t1 →
        ∃ mtid_s1 stid_s1, ths.*1 !! mtid_s1 = Some stid_s1 ∧
        ∀ (res_t2 res_s2 : Σ),
        ✓ res_s2 →
        (Own res_s2 ⊢ |==> Own res_t2 ∗ Priv) →
        gpaco7 _gsim (cpn7 _gsim) r g (lstateT Σ * Any.t)%type
          (lstateT Σ * Any.t)%type RR smj_top smj_top
        (LModTr.interp_stateE Any.t
          (iterV (LModTr.handle_callE (prog_s ctx rs_s))
            (stid_s1, <[tid_s:=⇓cris (tau;;
              ⇓sb(msk_scp scp msk_true)
                (option_Assume N;;;
                 ⇓smod(∅) 𝒴@{N});;; k_s)]> tp_s))
          (st_src ths mtid_s1, res_s2))
        (LModTr.interp_stateE Any.t
          (iterV (LModTr.handle_callE (prog_t ctx rs_t))
            (stid_t1, <[tid_t:=⇓cris (tau;;
              ⇓sb(msk_scp scp msk_true)
                (option_Assume N;;;
                 ⇓smod(∅) 𝒴@{N});;; k_t)]> tp_t))
          (st_tgt ths mtid_t1, res_t2))) →
    gpaco7 _gsim (cpn7 _gsim) r g (lstateT Σ * Any.t)%type (lstateT Σ * Any.t)%type RR p_s p_t
      (LModTr.interp_stateE Any.t
        (iterV (LModTr.handle_callE (prog_s ctx rs_s))
          (tid_s, tp_s))
        (st_src ths mtid_s, res_s))
      (LModTr.interp_stateE Any.t
        (iterV (LModTr.handle_callE (prog_t ctx rs_t))
          (tid_t, tp_t))
        (st_tgt ths mtid_t, res_t)).
  Proof using H.
    intros Hwfsrc Hwftgt. revert res_t res_s p_s p_t tp_s tp_t.
    gcofix CIH.
    intros res_t res_s p_s p_t tp_s tp_t Hst1 Hst2 Hres Hr
      Htids Htidt ? Hk2.
    eapply lookup_lt_Some in Htids as ?, Htidt as ?.
    revert Htids Htidt; rewrite yield_namespace_unfold; intros Htids Htidt.
    eapply gsim_tau_tgt; [rewrite Htidt; do 2 f_equal; hnorm_itr|].
    eapply gsim_tau_src; [rewrite Htids; do 2 f_equal; hnorm_itr|].
    eapply gsim_Choose_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    intros [[|]|]; rewrite list_insert_insert; cycle 1.
    { ghcNormT.
      eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      exists (Some false). ghcNormS. rewrite list_insert_insert.
      zprogress. gbase.
      eapply CIH; (try by lookup_tac); auto; rewrite ?list_insert_insert //.
    }
    { ghcNormT.
      eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      exists (Some false). ghcNormS. rewrite list_insert_insert.
      eapply gpaco7_mon; eauto.
    }
    eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    exists (Some true). rewrite list_insert_insert. ired.
    ghcNormS. ghcNormT.
    rewrite option_Guarantee_sred.
    eapply gsim_option_Guarantee_both_view;
      [lookup_tac; s; do 2 f_equal
      |lookup_tac; s; do 2 f_equal
      |auto|eauto|].
    intros res_t1 res_s1 Hres_s1 Hr1.
    simpl. rewrite ?list_insert_insert.

    ghcNormS; ghcNormT; rewrite lookup_empty.
    eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    ghcNormS. rewrite list_insert_insert.
    eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    ghcNormT. rewrite list_insert_insert.

    eapply gsim_Call_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    rewrite list_insert_insert. ghcNormS.
    eapply gsim_Call_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    rewrite list_insert_insert. ghcNormT.

    rewrite prog_s_yield // prog_t_yield //=.
    rewrite /yield /SchI.yield /cfunU; ired; rewrite -?interpV_bind.
    eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    rewrite list_insert_insert.
    eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    rewrite list_insert_insert.

    eapply gsim_SGet_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
    rewrite list_insert_insert.
    subst st_tgt; match goal with | |- context[?st !! ?k] => state_lookup_simpl st k Hst2 end.
    eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    rewrite list_insert_insert.

    ghcNormS.
    eapply gsim_SGet_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
    rewrite list_insert_insert.
    assert (Hths_src :
      (({[SchI.v_ths # ths↑; SchI.v_tid # mtid_s↑]}) +# st_ctx) !! SchI.v_ths =
        Some (Some (ths↑))).
    { eapply lookup_union_with_l; [exact Hst1|]. rewrite lookup_insert //. }
    rewrite Hths_src.
    eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    rewrite list_insert_insert.

    eapply gsim_GetTid_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
    rewrite list_insert_insert. ghcNormS.
    eapply gsim_GetTid_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
    rewrite list_insert_insert. ghcNormT.

    eapply gsim_SGet_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
    rewrite list_insert_insert.
    match goal with | |- context[?st !! ?k] => state_lookup_simpl st k Hst2 end.

    eapply gsim_SGet_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
    rewrite list_insert_insert.
    assert (Htid_src :
      (({[SchI.v_ths # ths↑; SchI.v_tid # mtid_s↑]}) +# st_ctx) !! SchI.v_tid =
        Some (Some (mtid_s↑))).
    { eapply lookup_union_with_l; [exact Hst1|]. solve_map_lookup_symbolic Hst1. }
    rewrite Htid_src.
    ghcNormS. ghcNormT.

    destruct (ths !! mtid_s) as [[? ?]|] eqn : HtcSimpl; rewrite HtcSimpl; cycle 1.
    { ghcNormS.
      eapply gsim_Take_src with (X := False);
        [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss.
    }
    ghcNormS. case_decide; subst; cycle 1.
    { ghcNormS.
      eapply gsim_Take_src with (X := False);
        [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss.
    }

    hexploit Hk2; [rewrite list_lookup_fmap HtcSimpl //|]; clear Hk2.
    intros [[[? ?] [Hthst ?]]%list_lookup_fmap_Some Hk2]; rewrite Hthst /=; clarify; s.
    ghcNormT. case_decide; ss. ghcNormT. rewrite /choose_index. ghcNormS.

    eapply gsim_Choose_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    intros [[mtid_t1 stid_t1] Hmtid_t1]; rewrite list_insert_insert. ghcNormT; ss.

    hexploit (Hk2 mtid_t1 stid_t1); eauto. clear Hk2; intros [mtid_s1 [stid_s1 [Hmtid_s1 Hk2]]].
    eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    eexists (exist _ (mtid_s1, stid_s1) Hmtid_s1); rewrite list_insert_insert. ghcNormS.

    eapply gsim_SPut_tgt; auto; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
    rewrite list_insert_insert. ghcNormT.
    eapply gsim_SPut_src; auto; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
    rewrite list_insert_insert. ghcNormS.
    eapply gsim_tau_src; auto; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
    rewrite list_insert_insert. ghcNormS.
    eapply gsim_tau_tgt; auto; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
    rewrite list_insert_insert. ghcNormT.

    eapply gsim_Yield_src; auto; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
    rewrite list_insert_insert. ghcNormS.
    eapply gsim_Yield_tgt; auto; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
    rewrite list_insert_insert. ghcNormT. ired.
    assert (Hvtid_src : is_Some
      (({[SchI.v_ths # ths↑; SchI.v_tid # mtid_s↑]}
        : gmap key (option Any.t)) !! SchI.v_tid)).
    { rewrite lookup_insert_ne ?lookup_insert //; ii; clarify. }
    assert (Hstate_src :
      <[SchI.v_tid := Some (mtid_s1↑)]> (st_src ths mtid_s) =
        st_src ths mtid_s1).
    { unfold st_src.
      rewrite (insert_union_with_l' _ _ _ _ Hst1 Hvtid_src).
      rewrite insert_commute; [rewrite insert_insert //|ii; clarify]. }
    assert (Hvtid_tgt : is_Some
      (({[SchI.v_ths # ths↑; SchI.v_tid # mtid_t↑]}
        : gmap key (option Any.t)) !! SchI.v_tid)).
    { rewrite lookup_insert_ne ?lookup_insert //; ii; clarify. }
    assert (Hstate_tgt :
      <[SchI.v_tid := Some (mtid_t1↑)]>
        (({[SchI.v_ths # ths↑; SchI.v_tid # mtid_t↑]}) +# st_ctx) =
        ({[SchI.v_ths # ths↑; SchI.v_tid # mtid_t1↑]}) +# st_ctx).
    { rewrite (insert_union_with_l' _ _ _ _ Hst2 Hvtid_tgt).
      rewrite (insert_commute _ SchI.v_tid SchI.v_ths).
      2: { ii; clarify. }
      rewrite insert_insert. reflexivity. }
    rewrite Hstate_src Hstate_tgt.
    eapply gpaco7_mon; [greplace_s; [|greplace_t]| | ]; cycle 2.
    { eapply (Hk2 res_t1 res_s1); eauto. }
    { eauto. }
    { eauto. }
    { repeat f_equal; ss. rewrite SRed.bind option_Assume_sred //. }
    { repeat f_equal; ss. rewrite SRed.bind option_Assume_sred //. }
  (*SLOW*)Qed.

  Lemma gsim_option_Assume_Guarantee_src (N : option namespace)
      r g RR p_s p_t st_s prog_s tid_s tp_s
      scp k_s (res : Σ) itr_t :
    tp_s !! tid_s = Some (⇓cris (
      x <- ⇓sb(msk_scp scp msk_true)
        (⇓smod(∅) (option_Assume N;;; 𝒴@{N}));; k_s x)) →
    (gpaco7 _gsim (cpn7 _gsim) r g (lstateT Σ * Any.t)%type
      (lstateT Σ * Any.t)%type RR smj_top p_t
      (LModTr.interp_stateE Any.t (iterV (LModTr.handle_callE prog_s)
        (tid_s, <[tid_s := ⇓cris (
          trigger (Call SchHdr.yield.1 (tt↑));;;
          x <- ⇓sb(msk_scp scp msk_true)
            (option_Assume (N);;; ⇓smod(∅) 𝒴@{N});; k_s x)]> tp_s))
        (st_s, res))
      itr_t) →
    gpaco7 _gsim (cpn7 _gsim) r g (lstateT Σ * Any.t)%type (lstateT Σ * Any.t)%type RR p_s p_t
      (LModTr.interp_stateE Any.t
        (iterV (LModTr.handle_callE prog_s) (tid_s, tp_s)) (st_s, res))
      itr_t.
  Proof using.
    intros Htid_s Hk.
    eapply lookup_lt_Some in Htid_s as Hlen_s.
    destruct N as [N | ]; cycle 1.
    { rewrite SRed.bind SRed.ret SBRed.bind SBRed.ret bind_ret_l
        yield_namespace_unfold /= in Htid_s.
      eapply gsim_tau_src; [rewrite Htid_s; do 2 f_equal; hnorm_itr|].
      eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|]. exists (Some true).
      rewrite list_insert_insert.
      eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      rewrite list_insert_insert. rewrite lookup_empty. ghcNormS.
      greplace_s; last (eapply Hk; eauto).
      repeat f_equal. extensionalities. grind.
    }
    rewrite yield_namespace_unfold in Htid_s.
    eapply gsim_Assume_src; [rewrite Htid_s; do 2 f_equal; s; hnorm_itr|].
    intros res2 [? Hres2]. ghcNormS.
    eapply gsim_tau_src; [lookup_tac; do 2 f_equal; hnorm_itr|]. rewrite list_insert_insert.
    eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    exists (Some true). rewrite list_insert_insert. ghcNormS.
    eapply gsim_Guarantee_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    exists res; splits; auto.
    { eapply (Own_wand_valid res2); [rewrite Hres2; iIntros "> [? $] //"|auto]. }
    clear dependent res2.
    rewrite list_insert_insert. ghcNormS. rewrite lookup_empty.
    eapply gsim_tau_src; [lookup_tac; do 2 f_equal; hnorm_itr|]. rewrite list_insert_insert.
    greplace_s; last (eapply Hk; eauto).
    repeat f_equal.
    repeat (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
  Qed.

  Definition helping_gsim_rel : Type :=
    ∀ x x0 : Type,
      (x → x0 → Prop) → smj → smj →
      itree coreE x → itree coreE x0 → Prop.

  Definition helping_sim_inv
      (rt rs : Σ)
      (st_src st_tgt : gmap key (option Any.t))
      (tp_src tp_tgt : nat * list (itree (lmodE Σ) Any.t)) : Prop :=
    ∃ (tl : list (itree (lmodE Σ) Any.t * itree (lmodE Σ) Any.t *
          option thread_role))
        (mtid stid : nat) (ths : list (nat * option SAny.t)) st_ctx
        (reqmap : gmap nat help_state),
      st_src = {[SchI.v_ths # ths↑; SchI.v_tid # mtid↑]} +# st_ctx ∧
      st_tgt = {[SchI.v_ths # ths↑; SchI.v_tid # mtid↑]} +# st_ctx ∧
      tp_src = (stid, (fst ∘ fst <$> tl)) ∧
      tp_tgt = (stid, (snd ∘ fst <$> tl)) ∧
      reqmap_rel tl reqmap ∧
      (∀ i itr_s itr_t no, tl !! i = Some (itr_s, itr_t, no) →
        help_rel itr_s itr_t no ∧ thread_role_wf stid ths i no) ∧
      map_Forall (const is_Some) st_src ∧
      map_Forall (const is_Some) st_tgt ∧
      res_rel reqmap rt rs.

  Definition helping_sim_coind
      (ctx : Mod.t) (r : helping_gsim_rel)
      (rt rs : Σ)
      (st_src st_tgt : gmap key (option Any.t))
      (tp_src tp_tgt : nat * list (itree (lmodE Σ) Any.t))
      (f_t f_s : smj) : Prop :=
    r (lstateT Σ * Any.t)%type (lstateT Σ * Any.t)%type
      (λ r_s r_t, r_s.2 = r_t.2) f_s f_t
      (LModTr.interp_stateE Any.t
        (iterV (LModTr.handle_callE (prog_s ctx rs)) tp_src)
        (st_src, rs))
      (LModTr.interp_stateE Any.t
        (iterV (LModTr.handle_callE (prog_t ctx rt)) tp_tgt)
        (st_tgt, rt)).

  Definition helping_sim_goal
      (ctx : Mod.t) (r : helping_gsim_rel)
      (rt rs : Σ)
      (st_src st_tgt : gmap key (option Any.t))
      (tp_src tp_tgt : nat * list (itree (lmodE Σ) Any.t))
      (f_t f_s : smj) : Prop :=
    gpaco7 _gsim (cpn7 _gsim) bot7 r
      (lstateT Σ * Any.t)%type (lstateT Σ * Any.t)%type
      (λ r_s r_t, r_s.2 = r_t.2) f_s f_t
      (LModTr.interp_stateE Any.t
        (iterV (LModTr.handle_callE (prog_s ctx rs)) tp_src)
        (st_src, rs))
      (LModTr.interp_stateE Any.t
        (iterV (LModTr.handle_callE (prog_t ctx rt)) tp_tgt)
        (st_tgt, rt)).
End HelpingOnOff.
