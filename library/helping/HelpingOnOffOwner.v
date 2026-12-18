From CRIS.common Require Import CRIS.
From CRIS.modules Require Import LMod SMod.
From CRIS.simulations.gsim Require Import
  GSim GSimAdequacy GSimTactics GSimAux GSimMod.
From CRIS.filter Require Import CallFilter.
From CRIS.scheduler Require Import SchHeader SchI SchA.
From CRIS.helping Require Export HelpingOnOffBase.
From CRIS.helping Require Import HelpingOnOffAux HelpingOnOffResource.

Section HelpingOnOffOwner.
  Import HelpingOn.
  Context `{!crisG Γ Σ α β τ _S _I, !schGS, !helpingGS}.
  Context (mn : string) (msk : gset string).
  Context (jobs : SAny.t → itree crisE (SAny.t + SAny.t)).

  Local Notation mod_src :=
    (HelpingOff.t mn jobs ★ CFilter.filter msk SchI.t).
  Local Notation mod_tgt :=
    (HelpingOn.t mn jobs ★ CFilter.filter msk SchI.t).

  Notation prog_s ctx rs := (LMod.prog
    (Mod.to_lmod
      ((SMod.to_mod ∅ (HelpingOff.Mod mn jobs)
      ★ CFilter.filter msk (SMod.to_mod ∅ SchI.smod)) ★ ctx) rs)).
  Notation prog_t ctx rs := (LMod.prog
    (Mod.to_lmod
      ((SMod.to_mod ∅ (HelpingOn.Mod mn jobs)
      ★ CFilter.filter msk (SMod.to_mod ∅ SchI.smod)) ★ ctx) rs)).

  Local Lemma wf_src ctx :
    Mod.wf (mod_tgt ★ ctx) → Mod.wf (mod_src ★ ctx).
  Proof using. apply helping_onoff_wf_src. Qed.
  Local Notation help_t := (help_t mn jobs).
  Local Notation yield := (yield msk).
  Local Notation prog_t_help := (prog_t_help mn msk jobs).
  Local Notation prog_s_yield := (prog_s_yield mn msk jobs).
  Local Notation reqmap_rel_owner_pend_inprogress :=
    (reqmap_rel_owner_pend_inprogress mn msk jobs).
  Local Notation reqmap_rel_owner_inprogress_done :=
    (reqmap_rel_owner_inprogress_done mn msk jobs).
  Local Notation reqmap_rel_owner_id_2 :=
    (reqmap_rel_owner_id_2 mn msk jobs).
  Local Notation helpee_pend_t := (helpee_pend_t mn jobs).
  Local Notation helpee_inprogress_s :=
    (helpee_inprogress_s mn jobs).
  Local Notation helpee_inprogress_t :=
    (helpee_inprogress_t mn jobs).
  Local Notation helper_inprogress_t :=
    (helper_inprogress_t mn jobs).
  Local Notation owner_prehelp_resume_t :=
    (owner_prehelp_resume_t mn jobs).
  Local Notation owner_prehelp_loop_t :=
    (owner_prehelp_loop_t mn jobs).
  Local Notation owner_prehelp_help_t :=
    (owner_prehelp_help_t mn jobs).
  Local Notation helpee_done_s := (helpee_done_s mn).
  Local Notation helpee_done_owned_s := (helpee_done_owned_s mn).
  Local Notation helpee_inprogress_owned_s :=
    (helpee_inprogress_owned_s mn jobs).
  Local Notation helpee_inprogress_resume_s :=
    (helpee_inprogress_resume_s mn jobs).
  Local Notation helpee_inprogress_resume_s_eq :=
    (helpee_inprogress_resume_s_eq mn jobs).
  Local Notation prehelp_step_unfold_fun :=
    (prehelp_step_unfold_fun mn).
  Local Notation owner_prehelp_loop_normal_t :=
    (owner_prehelp_loop_normal_t mn jobs).
  Local Notation owner_prehelp_loop_normal_t_eq :=
    (owner_prehelp_loop_normal_t_eq mn jobs).
  Local Notation helpee_done_owned_s_unfold :=
    (helpee_done_owned_s_unfold mn).
  Local Notation helpee_done_owned_s_after_assume :=
    (helpee_done_owned_s_after_assume mn).
  Local Notation owner_helping_view :=
    (owner_helping_view mn jobs).
  Local Notation owner_helping_job_itr :=
    (owner_helping_job_itr jobs).
  Local Notation owner_helping_job_k :=
    (owner_helping_job_k mn).
  Local Notation owner_helping_view_owned_unfold :=
    (owner_helping_view_owned_unfold mn jobs).
  Local Notation owner_helping_view_unfold :=
    (owner_helping_view_unfold mn jobs).
  Local Notation owner_helping_pend :=
    (owner_helping_pend mn jobs).
  Local Notation owner_helping_inprogress :=
    (owner_helping_inprogress mn jobs).
  Local Notation owner_helping_done :=
    (owner_helping_done mn jobs).
  Local Notation help_rel := (help_rel mn msk jobs).
  Local Notation help_rel_helpee_pending_steps :=
    (help_rel_helpee_pending_steps mn msk jobs).
  Local Notation help_rel_helpee_incoming_steps :=
    (help_rel_helpee_incoming_steps mn msk jobs).
  Local Notation help_rel_helpee_done :=
    (help_rel_helpee_done mn msk jobs).
  Local Notation help_rel_helpee_inprogress :=
    (help_rel_helpee_inprogress mn msk jobs).
  Local Notation help_rel_helpee_pend :=
    (help_rel_helpee_pend mn msk jobs).
  Local Notation help_rel_job_loop :=
    (help_rel_job_loop mn msk jobs).
  Local Notation help_rel_owner_foreign_helper_inprogress :=
    (help_rel_owner_foreign_helper_inprogress mn msk jobs).
  Local Notation help_rel_owner_helper_inprogress :=
    (help_rel_owner_helper_inprogress mn msk jobs).
  Local Notation help_rel_owner_prehelp_help_owned :=
    (help_rel_owner_prehelp_help_owned mn msk jobs).
  Local Notation help_rel_owner_prehelp_loop_done_owned :=
    (help_rel_owner_prehelp_loop_done_owned mn msk jobs).
  Local Notation help_rel_owner_prehelp_loop_owned :=
    (help_rel_owner_prehelp_loop_owned mn msk jobs).
  Local Notation help_rel_owner_prehelp_resume :=
    (help_rel_owner_prehelp_resume mn msk jobs).
  Local Notation help_rel_owner_prehelp_resume_done :=
    (help_rel_owner_prehelp_resume_done mn msk jobs).
  Local Notation help_rel_owner_prehelp_resume_inprogress :=
    (help_rel_owner_prehelp_resume_inprogress mn msk jobs).
  Local Notation gsim_Yield_tgt := (gsim_Yield_tgt mn msk jobs).

  Context (ctx : Mod.t) (WF : Mod.wf (mod_tgt ★ ctx)).
  Context (r : helping_gsim_rel).
  Context (CIH :
    ∀ (rt rs : Σ)
      (st_src st_tgt : gmap key (option Any.t))
      (tp_src tp_tgt : nat * list (itree (lmodE Σ) Any.t))
      (f_t f_s : smj),
      helping_sim_inv mn msk jobs rt rs st_src st_tgt tp_src tp_tgt →
      helping_sim_coind mn msk jobs ctx r
        rt rs st_src st_tgt tp_src tp_tgt f_t f_s).

  Lemma helping_sim_owner
      (rt rs : Σ) (f_t f_s : smj)
      (tl : list
        (itree (lmodE Σ) Any.t * itree (lmodE Σ) Any.t *
          option thread_role))
      (mtid stid : nat) (ths : list (nat * option SAny.t))
      (st_ctx : gmap key (option Any.t)) (reqmap : gmap nat help_state)
      (Hreqmap : reqmap_rel tl reqmap)
      (Hlookup :
        ∀ i itr_s itr_t no, tl !! i = Some (itr_s, itr_t, no) →
          help_rel itr_s itr_t no ∧ thread_role_wf stid ths i no)
      (Hst1 Hst2 : map_Forall (const is_Some)
        ({[SchI.v_ths # ths↑; SchI.v_tid # mtid↑]} +# st_ctx))
      (Hres : res_rel reqmap rt rs)
      (Hrs : ✓ rs)
      (Hr : Own rs ⊢ |==> Own rt ∗ HelpAuth reqmap ∗ HelpRun reqmap)
      (itr_src itr_tgt : itree (lmodE Σ) Any.t)
      (phase : owner_phase) (rid : nat) (st : help_state)
      (roles : client_roles)
      (Htid :
        tl !! stid =
          Some (itr_src, itr_tgt,
            Some (ThreadOwner phase (rid, st, roles)))) :
    helping_sim_goal mn msk jobs ctx r rt rs
      ({[SchI.v_ths # ths↑; SchI.v_tid # mtid↑]} +# st_ctx)
      ({[SchI.v_ths # ths↑; SchI.v_tid # mtid↑]} +# st_ctx)
      (stid, (fst ∘ fst <$> tl))
      (stid, (snd ∘ fst <$> tl)) f_t f_s.
  Proof.
    unfold helping_sim_goal.
    { destruct phase.
      { destruct st as [N arg| |ret].

    { (* 1. pending client *)
      apply lookup_lt_Some in Htid as Hstid_cur_length.
      pose proof Htid as Htid'.
      apply Hlookup in Htid' as [Hcase _]. inv Hcase.
      eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].

      eapply gsim_option_Assume_both_view;
        [lookup_tac; do 2 f_equal; hnorm_itr
        |lookup_tac; do 2 f_equal; hnorm_itr
        |auto|eauto|].
      intros rt1 rs1 Hrs1 Hr1.
      rewrite !list_insert_insert. ghcNormT. ghcNormS.

      eapply gsim_Yield_tgt; (eauto using wf_src); (try by lookup_tac; s; do 2 f_equal; hnorm_itr).
      { (* 2.1. do the job *)
        rewrite !list_insert_insert. ghcNormT.

        (* Pend -> InProgress *)
        rewrite /HelpingOn.try_run.
        eapply gsim_Choose_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros [ret0|]; rewrite list_insert_insert; ghcNormT.
        { eapply gsim_Guarantee_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros rt2 [Hrt2 Hupd].
          pose proof (res_rel_observe reqmap rt1 rs1 rid ret0 rt2
            (conj Hrs1 Hr1) Hupd) as [Hdone _].
          eapply reqmap_rel_Some in Hreqmap as Hpend; eauto. congruence.
        }
        eapply gsim_Choose_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros N2; rewrite list_insert_insert; ghcNormT.
        eapply gsim_Choose_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros arg2; rewrite list_insert_insert; ghcNormT.
        eapply gsim_Guarantee_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros rt2 [Hrt2 Hupd].
        pose proof (res_rel_claim reqmap rt1 rs1 rid N2 arg2 rt2
          (conj Hrs1 Hr1) Hupd) as [Hpend Hres2].
        eapply reqmap_rel_Some in Hreqmap as Hpending; eauto.
        rewrite Hpending in Hpend.
        injection Hpend as HN Harg. subst N2. subst arg2.
        rewrite list_insert_insert. ghcNormT.
        pose proof Hres2 as [Hrs2 Hr2].

        generalize arg at 1 2.
        revert Hrs2 Hr2; generalize rt2 rs1. gcofix CIH2.
        clear dependent rt1 rt2 rs1.
        intros rt1 rs1 Hrs1 Hr1 arg1. zprogress.
        rewrite unfold_iter.
        eapply gsim_Yield_tgt; eauto using wf_src; (try by lookup_tac; s; do 2 f_equal; hnorm_itr).
        { (* direct job execution *)
          rewrite !list_insert_insert. ghcNormT.
          rewrite {1}yield_namespace_unfold.
          eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          rewrite list_insert_insert.
          eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s. exists None.
          rewrite list_insert_insert. ghcNormS.
          zprogress with smj_bot smj_bot _ _.
          eapply gsim_jobs_both_view; rewrite ?length_fmap //.
          intros rt2 rs2 [j2|ret1] Hrs2 Hr2.
          { (* repeat *)
            eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
            eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
            rewrite !list_insert_insert.
            rewrite {1}unfold_iter. ghcNormS.
            greplace_s; cycle 1.
            { gbase. eapply (CIH2 rt2 rs2 Hrs2 Hr2 j2); eauto. }
            repeat f_equal; grind.
          }

          (* job done *)
          clear CIH2.
          rewrite {1}yield_namespace_unfold.
          eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          rewrite list_insert_insert.
          eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s. exists None.
          rewrite list_insert_insert. ghcNormS.

          ghcNormT.
          assert (Hip : (<[rid:=InProgress]> reqmap) !! rid = Some InProgress)
            by apply lookup_insert.
          pose proof (res_rel_publish (<[rid:=InProgress]> reqmap) rt2 rs2 rid ret1
            Hip (conj Hrs2 Hr2)) as [rt3 [Hrt3 [Hupd3 Hres3]]].
          eapply gsim_Assume_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          exists rt3; splits; [done|exact Hupd3|].
          rewrite list_insert_insert. ghcNormT.

          gbase. eapply (CIH rt3 rs2); try by des; eauto.
          eexists (<[stid := (_, _, None)]> tl), _, _, _, _,
            (<[rid:=Done ret1]> reqmap); ss; esplits; eauto.
          { rewrite list_fmap_insert //=. }
          { rewrite list_fmap_insert //=. }
          { eapply reqmap_rel_done_2; eauto. }
          { intros i; destruct (decide (i = stid)); subst; cycle 1.
            { intros ??? Hlookup_i.
              rewrite list_lookup_insert_ne //= in Hlookup_i.
              pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
              split; first exact Hrel_i.
              eapply thread_role_wf_switch; eauto.
            }
            { rewrite list_lookup_insert; ii; clarify. }
          }
          { rewrite insert_insert in Hres3. exact Hres3. }
        }

        (* freeze during job execution *)
        clear CIH2.
        intros Hmtid; split; first done.
        intros mtidn_t stidn_t Hmtidn_t; exists mtidn_t, stidn_t; split; first done.
        intros rt2 rs2 Hrs2 Hr2.
        rewrite !list_insert_insert. ghcNormS; ghcNormT.
        eapply map_Forall_insert_union_with with (k:=SchI.v_tid) in Hst1 as Hsts2; revert Hsts2.
        repeat match goal with
        | H : map_Forall _ ?a |- context [base.insert ?k1 (Some ?v1) ?a] =>
          state_insert_simpl k1 v1 H
        end.
        intros Hsts2.
        pose proof Hsts2 as Hstt2.
        zprogress. gbase. eapply (CIH rt2 rs2); eauto.
        eexists (<[stid := (_, _, Some (ThreadOwner OwnerActive
          (rid, InProgress, (None, None))))]> tl),
          _, _, _, _, (<[rid:=InProgress]> reqmap); esplits; eauto.
        { rewrite list_fmap_insert //=. }
        { rewrite list_fmap_insert //=. }
        { eapply reqmap_rel_pend; eauto. }
        { intros i; destruct (decide (i = stid)); subst; cycle 1.
          { intros ??? Hlookup_i.
            rewrite list_lookup_insert_ne //= in Hlookup_i.
            pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
            split; first exact Hrel_i.
            exact (thread_role_wf_switch stid stidn_t ths i no n Hwf_i).
          }
          { rewrite list_lookup_insert; ii; clarify. split.
            { eapply (help_rel_job_loop); eauto.
              { rewrite /helpee_inprogress_s. f_equal.
                repeat (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
              }
              { rewrite /helpee_inprogress_t. f_equal.
                repeat (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
              }
            }
            done.
          }
        }
        { exact (conj Hrs2 Hr2). }
      }
      (* 2.2. freeze *)
      intros Hmtid; split; first done.
      intros mtidn_t stidn_t Hmtidn_t; exists mtidn_t, stidn_t; split; first done.
      intros rt2 rs2 Hrs2 Hr2.
      rewrite !list_insert_insert.
      eapply map_Forall_insert_union_with with (k:=SchI.v_tid) in Hst1 as Hsts; revert Hsts.
      repeat match goal with
      | H : map_Forall _ ?a |- context [base.insert ?k1 (Some ?v1) ?a] =>
        state_insert_simpl k1 v1 H
      end.
      intros Hsts.
      pose proof Hsts as Hstt.
      zprogress. gbase. eapply (CIH rt2 rs2); eauto.
      eexists (<[stid := (_, _, Some (ThreadOwner OwnerActive
        (rid, Pend N arg, (None, None))))]> tl),
        _, _, _, _, reqmap; esplits; eauto.
      { rewrite list_fmap_insert //=. }
      { rewrite list_fmap_insert //=. }
      { eapply reqmap_rel_id; eauto. }
      { intros i; destruct (decide (i = stid)); subst; cycle 1.
        { intros ??? Hlookup_i.
          rewrite list_lookup_insert_ne //= in Hlookup_i.
          pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
          split; first exact Hrel_i.
          eapply thread_role_wf_switch; eauto.
        }
        { rewrite list_lookup_insert; ii; clarify. split.
          { eapply (help_rel_helpee_pend); eauto.
            { rewrite /helpee_inprogress_s. f_equal.
              repeat (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
            }
            { rewrite /helpee_pend_t. f_equal.
              repeat (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
            }
          }
          apply list_lookup_fmap_Some in Hmtid as [[? ?] [? ?]]; clarify.
          rewrite /thread_role_wf /=. esplits; eauto.
        }
      }
      { exact (conj Hrs2 Hr2). }
    }

    { (* 2. InProgress client *)
      eapply Hlookup in Htid as Htid'; destruct Htid' as [Hrel Hex].
      eapply lookup_lt_Some in Htid as Htidlen.
      inv Hrel; ss.
      { (* 2.1. self job *)
        eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        eapply gsim_option_Assume_both_view;
          [lookup_tac; do 2 f_equal; hnorm_itr
          |lookup_tac; do 2 f_equal; hnorm_itr
          |auto|eauto|].
        intros rt1 rs1 Hrs1 Hr1.
        rewrite !list_insert_insert. ghcNormT. ghcNormS.

        generalize arg. revert Hrs1 Hr1. generalize rt1 rs1.
        gcofix CIH2.
        clear dependent rt1 rs1.
        intros rt1 rs1 Hrs1 Hr1 arg2.
        eapply gsim_Yield_tgt; (eauto using wf_src);
            (try by lookup_tac; s; do 2 f_equal; hnorm_itr); cycle 1.
        { (* 2.1.1. re-yield *)
          clear CIH2.
          intros; split; first done.
          intros mtidn_t stidn_t Hmtidn_t; exists mtidn_t, stidn_t; split; first done.
          intros rt2 rs2 Hrs2 Hr2.
          rewrite !list_insert_insert.
          eapply (map_Forall_insert_union_with _ _ SchI.v_tid) in Hst1 as Hst1'; revert Hst1'.
          repeat match goal with
          | H : map_Forall _ ?a |- context [base.insert ?k1 (Some ?v1) ?a] =>
            state_insert_simpl k1 v1 Hst1
          end.
          intros Hst1'; eauto.

          pose proof Hst1' as Hst2'.

          zprogress. gbase. eapply (CIH rt2 rs2); try by des.

          eexists (<[stid := (_, _, _)]> tl), _, _, _, _, reqmap;
            ss; esplits; eauto.
          { rewrite list_fmap_insert //=. }
          { rewrite list_fmap_insert //=. }
          { eapply reqmap_rel_id; eauto. }
          { intros i; destruct (decide (i = stid)); subst; cycle 1.
            { intros ??? Hlookup_i.
              rewrite list_lookup_insert_ne //= in Hlookup_i.
              pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
              split; first exact Hrel_i.
              eapply thread_role_wf_switch; eauto.
            }
            { rewrite list_lookup_insert; ii; clarify.
              split; ss. esplits; eauto.
              eapply help_rel_job_loop; eauto.
              { rewrite /helpee_inprogress_s; repeat f_equal; grind.
                repeat (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
              }
              { rewrite /helpee_inprogress_t; repeat f_equal; grind.
                repeat (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
              }
            }
          }
          { exact (conj Hrs2 Hr2). }
        }

        (* 2.1.2. do some job *)
        rewrite !list_insert_insert.
        rewrite {1}yield_namespace_unfold.
        eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        rewrite list_insert_insert.
        eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        exists None. rewrite list_insert_insert. ghcNormS. ghcNormT.

        zprogress with smj_bot smj_bot _ _.
        eapply gsim_jobs_both_view;
          try by rewrite ?length_insert ?length_fmap.
        intros rt2 rs2 [arg1|ret1] Hrs2 Hr2.
        { (* repeat *)
          eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          rewrite !list_insert_insert.
          rewrite {1 2}unfold_iter. ghcNormS. ghcNormT.
          greplace_s; cycle 1.
          { greplace_t; cycle 1.
            { gbase. eapply (CIH2 rt2 rs2 Hrs2 Hr2 arg1); eauto. }
            repeat f_equal; grind.
          }
          repeat f_equal; grind.
        }
        (* done *)
        clear CIH2.
        assert (Hip : reqmap !! rid = Some InProgress).
        { eapply reqmap_rel_Some; eauto. }
        pose proof (res_rel_publish reqmap rt2 rs2 rid ret1 Hip
          (conj Hrs2 Hr2)) as [rt3 [Hrt3 [Hupd3 Hres3]]].
        eapply gsim_Assume_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        exists rt3; splits; [done|exact Hupd3|].
        rewrite list_insert_insert. ghcNormT.

        rewrite {1}yield_namespace_unfold.
        eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        rewrite list_insert_insert.
        eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        exists None. rewrite list_insert_insert. ghcNormS.

        (* by coinduction *)
        zprogress. gbase. eapply (CIH rt3 rs2); eauto.
        eexists (<[stid := (⇓cris (ktr_s _), ⇓cris (ktr_t _), None)]> tl),
          _, _, _, _, (<[rid:=Done ret1]> reqmap).
        esplits; try match goal with | |- context[map_Forall _] => fail | |- _ => eauto end.
        { rewrite ?list_fmap_insert //=. }
        { rewrite ?list_fmap_insert //=. }
        { eapply reqmap_rel_done_2; eauto. }
        { intros i; destruct (decide (i = stid)).
          { subst; intros ??? Hin; rewrite list_lookup_insert in Hin; ss; clarify. }
          intros ??? Hin; rewrite ?list_lookup_insert_ne // in Hin; eapply Hlookup; eauto.
        }
      }

      (* 2.2. being helped *)
      eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      eapply gsim_option_Assume_both_view;
        [lookup_tac; do 2 f_equal; hnorm_itr
        |lookup_tac; do 2 f_equal; hnorm_itr
        |auto|eauto|].
      intros rt1 rs1 Hrs1 Hr1.
      rewrite !list_insert_insert. ghcNormT. ghcNormS.

      eapply gsim_Yield_tgt; (eauto using wf_src); (try by lookup_tac; s; do 2 f_equal; hnorm_itr);
        cycle 1.
      { (* 2.1.1. re-yield *)
        intros; split; first done.
        intros mtidn_t stidn_t Hmtidn_t; exists mtidn_t, stidn_t; split; first done.
        intros rt2 rs2 Hrs2 Hr2.
        rewrite !list_insert_insert.
        eapply (map_Forall_insert_union_with _ _ SchI.v_tid) in Hst1 as Hst1'; revert Hst1'.
        repeat match goal with
        | H : map_Forall _ ?a |- context [base.insert ?k1 (Some ?v1) ?a] =>
          state_insert_simpl k1 v1 Hst1
        end.
        intros Hst1'; eauto.

        pose proof Hst1' as Hst2'.

        zprogress. gbase. eapply (CIH rt2 rs2); try by des.

        eexists (<[stid := (_, _, _)]> tl), _, _, _, _, reqmap;
          ss; esplits; eauto.
        { rewrite list_fmap_insert //=. }
        { rewrite list_fmap_insert //=. }
        { eapply reqmap_rel_id; eauto. }
        { intros i; destruct (decide (i = stid)); subst; cycle 1.
          { intros ??? Hlookup_i.
            rewrite list_lookup_insert_ne //= in Hlookup_i.
            pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
            split; first exact Hrel_i.
            eapply thread_role_wf_switch; eauto.
          }
          { rewrite list_lookup_insert; ii; clarify.
            split; ss. esplits; eauto.
            eapply (help_rel_helpee_inprogress arg jobarg N); eauto.
            { rewrite /helpee_inprogress_s; repeat f_equal; grind.
              repeat (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
            }
            { rewrite /helpee_pend_t; repeat f_equal; grind.
              repeat (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
            }
          }
        }
        { exact (conj Hrs2 Hr2). }
      }
      (* 2.2.2. triggerNB *)
      rewrite !list_insert_insert. ghcNormT.
      rewrite /HelpingOn.try_run.
      assert (Hip : reqmap !! rid = Some InProgress).
      { eapply reqmap_rel_Some; eauto. }
      eapply gsim_Choose_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      intros [ret0|]; rewrite list_insert_insert; ghcNormT.
      { eapply gsim_Guarantee_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros rt2 [Hrt2 Hupd].
        pose proof (res_rel_observe reqmap rt1 rs1 rid ret0 rt2
          (conj Hrs1 Hr1) Hupd) as [Hdone _]. congruence.
      }
      eapply gsim_Choose_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      intros N2; rewrite list_insert_insert; ghcNormT.
      eapply gsim_Choose_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      intros arg2; rewrite list_insert_insert; ghcNormT.
      eapply gsim_Guarantee_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      intros rt2 [Hrt2 Hupd].
      pose proof (res_rel_claim reqmap rt1 rs1 rid N2 arg2 rt2
        (conj Hrs1 Hr1) Hupd) as [Hpend _]. congruence.
    }

    { (* 3. Done client *)
      apply lookup_lt_Some in Htid as Hstid_cur_length.
      pose proof Htid as Htid'.
      apply Hlookup in Htid' as [Hcase _]. inv Hcase.
      eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      ghcNormS; ghcNormT. rewrite option_Assume_sred.

      eapply gsim_option_Assume_both_view;
          [lookup_tac; do 2 f_equal
          |lookup_tac; do 2 f_equal
          |auto|eauto|].
      intros rt1 rs1 Hrs1 Hr1.
      rewrite !list_insert_insert. ghcNormT. ghcNormS.

      eapply gsim_Yield_tgt; (eauto using wf_src);
              (try by lookup_tac; s; do 2 f_equal; hnorm_itr).
      { (* 4.1. return *)
        rewrite !list_insert_insert. ghcNormT.
        rewrite /HelpingOn.try_run.
        assert (Hdone0 : reqmap !! rid = Some (Done ret)).
        { eapply reqmap_rel_Some; eauto. }
        eapply gsim_Choose_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros [ret0|]; rewrite list_insert_insert; ghcNormT.
        { eapply gsim_Guarantee_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros rt2 [Hrt2 Hupd].
          pose proof (res_rel_observe reqmap rt1 rs1 rid ret0 rt2
            (conj Hrs1 Hr1) Hupd) as [Hdone Hres2].
          rewrite Hdone0 in Hdone. inv Hdone.
          rewrite list_insert_insert. ghcNormT.

          rewrite {1}yield_namespace_unfold.
          eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          rewrite list_insert_insert.
          eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s. exists None.
          rewrite list_insert_insert. ghcNormS.
          zprogress. gbase. eapply (CIH rt2 rs1); eauto.
          eexists (<[stid := (_, _, None)]> tl), _, _, _, _, reqmap;
            ss; esplits; eauto.
          { rewrite list_fmap_insert //=. }
          { rewrite list_fmap_insert //=. }
          { eapply reqmap_rel_done; eauto. }
          { intros i; destruct (decide (i = stid)); subst; cycle 1.
            { intros ??? Hlookup_i.
              rewrite list_lookup_insert_ne //= in Hlookup_i.
              pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
              split; first exact Hrel_i.
              exact Hwf_i.
            }
            { rewrite list_lookup_insert; ii; clarify. }
          }
        }
        eapply gsim_Choose_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros N2; rewrite list_insert_insert; ghcNormT.
        eapply gsim_Choose_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros arg2; rewrite list_insert_insert; ghcNormT.
        eapply gsim_Guarantee_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros rt2 [Hrt2 Hupd].
        pose proof (res_rel_claim reqmap rt1 rs1 rid N2 arg2 rt2
          (conj Hrs1 Hr1) Hupd) as [Hpend _]. congruence.
      }

      intros; split; first done.
      intros mtidn_t stidn_t Hmtidn_t; exists mtidn_t, stidn_t; split; first done.
      intros rt2 rs2 Hrs2 Hr2.
      rewrite !list_insert_insert.
      eapply (map_Forall_insert_union_with _ _ SchI.v_tid) in Hst1 as Hst1'; revert Hst1'.
      repeat match goal with
      | H : map_Forall _ ?a |- context [base.insert ?k1 (Some ?v1) ?a] =>
        state_insert_simpl k1 v1 Hst1
      end.
      intros Hst1'; eauto.

      pose proof Hst1' as Hst2'.

      zprogress. gbase. eapply (CIH rt2 rs2); try by des.

      eexists (<[stid := (_, _, _)]> tl), _, _, _, _, reqmap;
        ss; esplits; eauto.
      { rewrite list_fmap_insert //=. }
      { rewrite list_fmap_insert //=. }
      { eapply reqmap_rel_id; eauto. }
      { intros i; destruct (decide (i = stid)); subst; cycle 1.
        { intros ??? Hlookup_i.
          rewrite list_lookup_insert_ne //= in Hlookup_i.
          pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
          split; first exact Hrel_i.
          eapply thread_role_wf_switch; eauto.
        }
        { rewrite list_lookup_insert; ii; clarify.
          split; ss. esplits; eauto.
          eapply (help_rel_helpee_done N rid arg); eauto.
          { rewrite /helpee_pend_t; repeat f_equal; grind.
            repeat (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
          }
          { rewrite SRed.bind option_Assume_sred. repeat f_equal; grind.
            repeat (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
          }
        }
      }
      { exact (conj Hrs2 Hr2). }
    }

      }
      { (* OwnerPrehelp *)
        pose proof Htid as Htid'.
        apply Hlookup in Htid' as [Hcase Hwf].
        inv Hcase.
        all: shelve.
      }
      { (* OwnerPrehelpResume *)
        pose proof Htid as Htid'.
        apply Hlookup in Htid' as [Hcase Hwf].
        inv Hcase.
        1-8: shelve.
        eapply gsim_tau_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        ghcNormT.
        rewrite /HelpingOn.prehelp unfold_iter
          /HelpingOn.prehelp_step. ghcNormT.
        eapply gsim_tau_tgt.
        { lookup_tac.
          - s. do 2 f_equal.
          - eapply lookup_lt_Some; eauto.
        }
        rewrite list_insert_insert. ghcNormT.
	        eapply (gsim_Yield_tgt
	          (HelpAuth reqmap ∗ HelpRun reqmap) N);
	          [by apply wf_src|exact WF|exact Hst1|exact Hst2
	          |exact Hrs|exact Hr
	          |by rewrite list_lookup_fmap Htid //=;
	              f_equal;
	              apply helpee_done_owned_s_after_assume
	          |by rewrite list_lookup_insert; [s|rewrite length_fmap;
	              eapply lookup_lt_Some; exact Htid]
	          | |].
	        { rewrite !list_insert_insert. ghcNormT.
	          eapply gsim_Choose_tgt.
	          { lookup_tac.
	            - s. do 2 f_equal.
	            - eapply lookup_lt_Some; eauto.
	          }
	          intros again. destruct again.
	          { (* continue prehelp *)
	            rewrite list_insert_insert. ghcNormT.
	            eapply gsim_Choose_tgt.
	            { lookup_tac.
	              - s. do 2 f_equal.
	              - eapply lookup_lt_Some; eauto.
	            }
	            intros selected. destruct selected.
	            - (* selected request *)
	              rewrite list_insert_insert. ghcNormT.
	              zprogress. gbase. eapply (CIH rt rs); eauto.
	              eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelp
	                (rid, Done ret, (None, None))))]> tl),
	                _, _, _, _, reqmap; ss; esplits; eauto.
	              { rewrite list_fmap_insert //=. }
	              { rewrite list_fmap_insert //=. }
	              { eapply reqmap_rel_owner_phase; eauto. }
	              { intros i; destruct (decide (i = stid)); subst; cycle 1.
	                { intros ??? Hlookup_i.
	                  rewrite list_lookup_insert_ne //= in Hlookup_i.
	                  exact (Hlookup _ _ _ _ Hlookup_i). }
	                rewrite list_lookup_insert; ii; clarify. split; last done.
	                eapply help_rel_owner_prehelp_help_owned
	                  with (itr_s_before := helpee_done_s N ret k_s)
	                    (itr_s_owned := helpee_done_owned_s N ret k_s).
	                { apply owner_helping_done. }
	                { apply helpee_done_owned_s_after_assume. }
	                { rewrite /owner_prehelp_help_t. f_equal.
	                  fold (HelpingOn.prehelp_step mn N).
	                  change (HelpingOn.prehelp mn N) with
	                    (ITree.iter (HelpingOn.prehelp_step mn N) ()).
	                  rewrite !SRed.bind !SBRed.bind ?SRed.ret ?SBRed.ret
	                    ?bind_ret_l !bind_bind.
	                  rewrite SRed.call SBRed.tau.
	                  change (SModTr.HoareCall
	                    (∅.1 !! funid (Helping.help mn)) None
	                    (Helping.help mn) N↑) with
	                    ((trigger (Call (Helping.help mn) N↑)) :
	                      itree crisE Any.t).
	                  rewrite bind_tau.
	                  f_equal.
	                  f_equal.
	                  etrans; first hnorm_itr.
	                  symmetry; etrans; first hnorm_itr.
	                  f_equal.
	                  extensionality r0.
	                  rewrite SBRed.ret bind_ret_l.
	                  etrans; first hnorm_itr.
	                  symmetry; etrans; first hnorm_itr.
	                  do 2 f_equal. }
	                exact H8.
	                eapply lookup_lt_Some; exact Htid.
	              }
	            - (* no selected request *)
	              rewrite list_insert_insert.
	              zprogress. gbase. eapply (CIH rt rs); eauto.
	              eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelpResume
	                (rid, Done ret, (None, None))))]> tl),
	                _, _, _, _, reqmap; ss; esplits; eauto.
	              { rewrite list_fmap_insert //=. }
	              { rewrite list_fmap_insert //=. }
	              { eapply reqmap_rel_id; eauto. }
	              { intros i; destruct (decide (i = stid)); subst; cycle 1.
	                { intros ??? Hlookup_i.
	                  rewrite list_lookup_insert_ne //= in Hlookup_i.
	                  exact (Hlookup _ _ _ _ Hlookup_i). }
	                rewrite list_lookup_insert; ii; clarify. split; last done.
	                eapply help_rel_owner_prehelp_loop_done_owned.
	                { symmetry. apply helpee_done_owned_s_after_assume. }
	                { etrans; last apply owner_prehelp_loop_normal_t_eq.
	                  rewrite /owner_prehelp_loop_normal_t
	                    /HelpingOn.try_run.
	                  fold (HelpingOn.prehelp_step mn N).
	                  change (HelpingOn.prehelp mn N) with
	                    (ITree.iter (HelpingOn.prehelp_step mn N) ()).
	                  rewrite prehelp_step_unfold_fun.
	                  rewrite ?interpV_bind ?SBRed.bind ?SRed.bind ?bind_bind.
	                  rewrite ?interpV_ret ?SBRed.ret ?SRed.ret ?bind_ret_l.
	                  rewrite ?interpV_tau ?SBRed.tau ?SRed.tau ?bind_tau.
	                  rewrite ?SRed.bind ?SBRed.bind ?interpV_bind ?bind_bind.
	                  rewrite ?SRed.ret ?SBRed.ret ?interpV_ret ?bind_ret_l.
	                  rewrite !SBRed.tau !interpV_tau !bind_tau.
	                  rewrite SRed.tau SBRed.tau interpV_tau bind_tau.
	                  rewrite SRed.ret SBRed.ret interpV_ret bind_ret_l.
	                  rewrite ?SBRed.ret ?interpV_ret ?bind_ret_l.
	                  rewrite SBRed.bind interpV_bind bind_bind.
	                  rewrite SRed.tau SBRed.tau interpV_tau bind_tau.
	                  apply tau_ext.
	                  apply tau_ext.
	                  apply bind_extk. intros [].
	                  rewrite SBRed.bind interpV_bind bind_bind.
	                  apply bind_extk. intros oret.
	                  symmetry. apply interpV_bind. }
	                { exact H8. }
	                eapply lookup_lt_Some; exact Htid. }
	          }
	          { (* exit prehelp *)
	          rewrite list_insert_insert. ghcNormS. ghcNormT.
	          rewrite /HelpingOn.try_run. ghcNormT.
	          assert (Htidlen : stid < length tl).
	          { eapply lookup_lt_Some; exact Htid. }
          assert (Hdone0 : reqmap !! rid = Some (Done ret)).
          { eapply reqmap_rel_Some; eauto. }
          eapply gsim_Choose_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros [ret0|]; rewrite list_insert_insert; ghcNormT.
          { eapply gsim_Guarantee_tgt;
              [lookup_tac; s; do 2 f_equal; hnorm_itr|].
            intros rt2 [Hrt2 Hupd].
            pose proof (res_rel_observe reqmap rt rs rid ret0 rt2
              (conj Hrs Hr) Hupd) as [Hdone Hres2].
            rewrite Hdone0 in Hdone. inv Hdone.
            rewrite list_insert_insert. ghcNormT.

            rewrite {1}yield_namespace_unfold.
            eapply gsim_tau_src;
              [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
            rewrite list_insert_insert.
            eapply gsim_Choose_src;
              [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
            exists None. rewrite list_insert_insert. ghcNormS.
            zprogress. gbase. eapply (CIH rt2 rs); eauto.
            eexists (<[stid := (_, _, None)]> tl), _, _, _, _, reqmap;
              ss; esplits; eauto.
            { rewrite list_fmap_insert //=. }
            { rewrite list_fmap_insert //=. }
            { eapply reqmap_rel_done; eauto. }
            { intros i; destruct (decide (i = stid)); subst; cycle 1.
              { intros ??? Hlookup_i.
                rewrite list_lookup_insert_ne //= in Hlookup_i.
                exact (Hlookup _ _ _ _ Hlookup_i). }
              rewrite list_lookup_insert; ii; clarify. }
          }
          eapply gsim_Choose_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros N2; rewrite list_insert_insert; ghcNormT.
          eapply gsim_Choose_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros arg2; rewrite list_insert_insert; ghcNormT.
          eapply gsim_Guarantee_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros rt2 [Hrt2 Hupd].
          pose proof (res_rel_claim reqmap rt rs rid N2 arg2 rt2
            (conj Hrs Hr) Hupd) as [Hpend _].
	          congruence.
	          }
	        }
	        intros Hmtid; split; first done.
	        intros mtidn_t stidn_t Hmtidn_t.
	        exists mtidn_t, stidn_t; split; first done.
	        intros rt2 rs2 Hrs2 Hr2.
	        rewrite !list_insert_insert.
	        eapply (map_Forall_insert_union_with _ _ SchI.v_tid)
	          in Hst1 as Hst1'; revert Hst1'.
	        repeat match goal with
	        | Hvalid : map_Forall _ ?a
	            |- context [base.insert ?k1 (Some ?v1) ?a] =>
	            state_insert_simpl k1 v1 Hvalid
	        end.
	        intros Hst1'. pose proof Hst1' as Hst2'.
	        zprogress. gbase. eapply (CIH rt2 rs2); eauto.
	        eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelpResume
	          (rid, Done ret, (None, None))))]> tl),
	          _, _, _, _, reqmap; ss; esplits; eauto.
	        { rewrite list_fmap_insert //=. }
	        { rewrite list_fmap_insert //=. }
	        { eapply reqmap_rel_id; eauto. }
	        { intros i; destruct (decide (i = stid)); subst; cycle 1.
	          { intros ??? Hlookup_i.
	            rewrite list_lookup_insert_ne //= in Hlookup_i.
	            pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
	            split; first exact Hrel_i.
	            eapply thread_role_wf_switch; eauto. }
	          rewrite list_lookup_insert; ii; clarify. split; last done.
	          eapply help_rel_owner_prehelp_resume_done; eauto.
	          { rewrite /helpee_done_s.
	            rewrite SRed.bind option_Assume_sred.
	            rewrite !SBRed.bind !bind_bind.
	            reflexivity. }
	          { rewrite /owner_prehelp_resume_t. f_equal.
	            fold (HelpingOn.prehelp_step mn N).
	            change (HelpingOn.prehelp mn N) with
	              (ITree.iter (HelpingOn.prehelp_step mn N) ()).
	            rewrite !SRed.bind !SBRed.bind ?SRed.ret ?SBRed.ret
	              ?bind_ret_l !bind_bind.
	            reflexivity. }
	          eapply lookup_lt_Some; exact Htid.
	        }
	        exact (conj Hrs2 Hr2).
	      }
    }
  Unshelve.
  3: {
    rewrite /owner_prehelp_help_t in Htid.
    eapply lookup_lt_Some in Htid as Htidlen.
    eapply gsim_tau_tgt;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    ghcNormT.
    eapply gsim_Call_tgt.
    { lookup_tac; s; do 2 f_equal. }
    rewrite list_insert_insert. ghcNormT.
    rewrite prog_t_help; [|exact WF]. s; ired.
    rewrite /help_t -!interpV_bind /HelpingOn.help.
    ghcNormT.
    eapply gsim_tau_tgt;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    rewrite list_insert_insert. ghcNormT.
	    ghcNormT.
	    eapply gsim_Choose_tgt;
	      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
	    intros rid_help. rewrite list_insert_insert. ghcNormT.
	    eapply gsim_Choose_tgt;
	      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
	    intros [ret_done|].
	    1: {
	      rewrite list_insert_insert. ghcNormT.
	      eapply gsim_Guarantee_tgt;
	        [lookup_tac; s; do 2 f_equal; hnorm_itr|].
	      intros rt2 [Hrt2 Hobserve].
	      pose proof (res_rel_observe reqmap rt rs rid_help ret_done rt2
	        Hres Hobserve) as [_ Hres2].
	      rewrite list_insert_insert. ghcNormT.
	      pose proof H4 as Howned_done.
	      eapply owner_helping_view_owned_unfold in Howned_done as
	        [A_done [itr_done [k_done [Howned_done Htail_done]]]].
	      rewrite Howned_done in Htid.
	      eapply gsim_tau_src;
	        [lookup_tac; s; do 2 f_equal; hnorm_itr|].
	      rewrite /yield_namespace_step. ghcNormS.
	      eapply gsim_Choose_src;
	        [lookup_tac; s; do 2 f_equal; hnorm_itr|].
	      exists (Some false). rewrite list_insert_insert. ghcNormS.
	      assert (Hdone_eq :
	        ⇓cris (
	          ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
	            (⇓smod(∅) 𝒴@{N});;;
	          x <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
	            (⇓smod(∅) itr_done);;
	          k_done x) = itr_src).
	      { rewrite interp_sandbox_yield_namespace_bind.
	        rewrite interpV_tau in Howned_done.
	        exact (eq_sym Howned_done). }
	      zprogress. gbase. eapply (CIH rt2 rs); eauto.
	      eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelp
	        (rid, st, (owner_incoming, None))))]> tl),
	        _, _, _, _, reqmap; ss; esplits; eauto.
	      { rewrite list_fmap_insert //=. }
	      { rewrite list_fmap_insert //=. }
	      { eapply reqmap_rel_id; eauto. }
	      { intros i; destruct (decide (i = stid)); subst; cycle 1.
	        { intros ??? Hlookup_i.
	          rewrite list_lookup_insert_ne //= in Hlookup_i.
	          exact (Hlookup _ _ _ _ Hlookup_i). }
	        rewrite list_lookup_insert; ii; clarify. split; last done.
	        eapply help_rel_owner_prehelp_loop_owned
	          with (N := N) (itr_s_before := itr_s_before); eauto.
	        rewrite Hdone_eq. exact H4.
	        rewrite /owner_prehelp_loop_t.
	        repeat (etrans; first hnorm_itr;
	          symmetry; etrans; first hnorm_itr; grind). }
	    }
	    rewrite list_insert_insert. ghcNormT.
	    eapply gsim_Choose_tgt;
	      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
	    intros N_help. rewrite list_insert_insert. ghcNormT.
    eapply gsim_Choose_tgt;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    intros arg_help. rewrite list_insert_insert. ghcNormT.
    eapply gsim_Guarantee_tgt;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    intros rt2 [Hrt2 Hclaim].
    pose proof (res_rel_claim reqmap rt rs
      rid_help N_help arg_help rt2 (conj Hrs Hr) Hclaim)
      as [Hrid_help Hres2].
    rewrite list_insert_insert. ghcNormT.

    pose proof Hres2 as [Hrs2 Hr2].
    pose proof H4 as Howned.
    eapply owner_helping_view_owned_unfold in Howned as
      [A_owner [itr_owner [k_owner [Howned Htail]]]].
    rewrite Howned in Htid.
    eapply gsim_tau_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    rewrite /yield_namespace_step.
    ghcNormS.
    eapply gsim_Choose_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    exists (Some true). rewrite list_insert_insert. ghcNormS.
    rewrite !option_Guarantee_sred.
    eapply gsim_option_Guarantee_both_view;
      [lookup_tac; do 2 f_equal
      |lookup_tac; do 2 f_equal
      |exact Hrs2|exact Hr2|].
    rewrite !list_insert_insert. intros rt3 rs3 Hrs3 Hr3.
    ghcNormS. rewrite lookup_empty.
    eapply gsim_tau_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    rewrite list_insert_insert.

    eapply gsim_Call_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr
      |rewrite list_insert_insert].
    rewrite prog_s_yield; auto using wf_src.
    rewrite /yield /SchI.yield /cfunU /fbody_trivial; ired.
    rewrite -interpV_bind.
    eapply gsim_tau_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr
      |rewrite list_insert_insert].
    ghcNormS.

    eapply gsim_SGet_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
    rewrite list_insert_insert.
    match goal with
    | |- context[?st !! ?k] => state_lookup_simpl st k Hst1
    end.
    eapply gsim_tau_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    rewrite list_insert_insert.
    eapply gsim_GetTid_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
    rewrite list_insert_insert.

    eapply gsim_SGet_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
    rewrite list_insert_insert.
    match goal with
    | |- context[?st !! ?k] => state_lookup_simpl st k Hst1
    end.
    ghcNormS.
    destruct (_ !! mtid) as [[stid_cur ro_cur]|] eqn : Hmtid; ss;
      cycle 1.
    { ghcNormS.
      eapply gsim_Take_src;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss. }
    destruct (decide (stid_cur = stid)) as [Heqstid|Hneqstid];
      [subst stid_cur|]; cycle 1.
    { ghcNormS. rewrite decide_False //. ghcNormS.
      eapply gsim_Take_src;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss. }
    ghcNormS. rewrite decide_True //. ghcNormS.
    rewrite /choose_index. ghcNormS.
    destruct (decide (rid_help = rid)) as [Hself|Hforeign].
    { subst rid_help.
      assert (Hroot : reqmap !! rid = Some st).
      { eapply reqmap_rel_Some; eauto. }
      rewrite Hroot in Hrid_help. injection Hrid_help as Hst.
      subst st. inv H4. inv Htail.
      apply inj_pair2 in H5. apply inj_pair2 in H8.
      subst itr_owner k_owner.
      eapply gsim_Choose_src;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      unshelve eexists.
      { exists (mtid, stid).
        rewrite /= list_lookup_fmap Hmtid //=. }
      rewrite list_insert_insert. ghcNormS.

      eapply gsim_SPut_src;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|exact Hst1|]; s.
      rewrite list_insert_insert. ghcNormS.
      eapply (map_Forall_insert_union_with _ _ SchI.v_tid)
        in Hst1 as Hsts; revert Hsts.
      repeat match goal with
      | Hvalid : map_Forall _ ?a
          |- context [base.insert ?k1 (Some ?v1) ?a] =>
          state_insert_simpl k1 v1 Hvalid
      end.
      intros Hsts.
      eapply gsim_tau_src; auto;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
      rewrite list_insert_insert. ghcNormS.
      eapply gsim_Yield_src; auto;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
      rewrite list_insert_insert. ghcNormS.

      eapply gsim_tau_src; auto;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      ghcNormT. ghcNormS. rewrite !option_Assume_sred.
      eapply gsim_option_Assume_both_view;
        [lookup_tac; do 2 f_equal
        |lookup_tac; do 2 f_equal
        |auto|eauto|].
      intros rt4 rs4 Hrs4 Hr4.
      rewrite !list_insert_insert. ghcNormT. ghcNormS.

      rewrite /owner_helping_job_itr.
      generalize arg_help at 1 2.
      revert Hrs4 Hr4; generalize rt4 rs4.
      gcofix CIH2.
      clear dependent rt4 rs4.
      intros rt4 rs4 Hrs4 Hr4 j1. zprogress.
      rewrite unfold_iter.
      eapply gsim_Yield_tgt; eauto using wf_src;
        (try by lookup_tac; s; do 2 f_equal; hnorm_itr).
      { rewrite !list_insert_insert. ghcNormT.
        rewrite {1}yield_namespace_unfold.
        eapply gsim_tau_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert.
        eapply gsim_Choose_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        exists None. rewrite list_insert_insert. ghcNormS.
        zprogress with smj_bot smj_bot _ _.
        eapply gsim_jobs_both_view; rewrite ?length_fmap //.
        intros rt5 rs5 [j2|ret1] Hrs5 Hr5.
        { eapply gsim_tau_src;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          eapply gsim_tau_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          rewrite !list_insert_insert.
          rewrite {1}unfold_iter. ghcNormS.
          greplace_s; cycle 1.
          { gbase. eapply (CIH2 rt5 rs5 Hrs5 Hr5 j2); eauto. }
          rewrite interp_sandbox_yield_namespace_bind.
          rewrite interpV_tau.
          repeat f_equal.
          symmetry. rewrite bind_bind.
          reflexivity. }

        clear CIH2. ghcNormS. ghcNormT.

        rewrite /owner_helping_job_k.
        eapply gsim_tau_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        rewrite list_insert_insert /yield_namespace_step. ghcNormS.
        eapply gsim_Choose_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        exists (Some true). rewrite list_insert_insert. ghcNormS.
        rewrite ?list_insert_insert option_Guarantee_sred.
        eapply gsim_option_Guarantee_both_view;
          [lookup_tac; s; do 2 f_equal
          |lookup_tac; s; do 2 f_equal
          |exact Hrs5|exact Hr5|].
        intros rt6 rs6 Hrs6 Hr6. simpl. rewrite ?list_insert_insert.
        ghcNormS. rewrite lookup_empty.
        eapply gsim_tau_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert.

        eapply gsim_Call_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr
          |rewrite list_insert_insert].
        rewrite prog_s_yield; auto using wf_src.
        rewrite /yield /SchI.yield /cfunU /fbody_trivial.
        rewrite /= bind_ret_l -interpV_bind.
        eapply gsim_tau_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr
          |rewrite list_insert_insert].
        ghcNormS.
        eapply gsim_SGet_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|exact Hsts|]; s.
        rewrite !list_insert_insert.
        match goal with
        | |- context[?st !! ?k] => state_lookup_simpl st k Hsts
        end.
        eapply gsim_tau_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        rewrite list_insert_insert.
        eapply gsim_GetTid_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert.

        eapply gsim_SGet_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
        rewrite list_insert_insert.
        match goal with
        | |- context[?st !! ?k] => state_lookup_simpl st k Hst1
        end.
        ghcNormS.
        rewrite Hmtid; des_ifs_safe; ss. ghcNormS.
        rewrite decide_True //. ghcNormS.
        rewrite /choose_index.
        eapply gsim_Choose_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        unshelve eexists.
        { exists (mtid, stid).
          rewrite list_lookup_fmap Hmtid //=. }
        rewrite list_insert_insert.

        eapply gsim_SPut_src; auto;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert. ghcNormS.
        eapply (map_Forall_insert_union_with _ _ SchI.v_tid)
          in Hsts as Hsts2; revert Hsts2.
        repeat match goal with
        | Hvalid : map_Forall _ ?a
            |- context [base.insert ?k1 (Some ?v1) ?a] =>
            state_insert_simpl k1 v1 Hvalid
        end.
        intros Hsts2.
        eapply gsim_tau_src; auto;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert.
        eapply gsim_Yield_src; auto;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert. ghcNormS.

        eapply gsim_tau_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        ghcNormS. ghcNormT. rewrite !option_Assume_sred.
        eapply gsim_option_Assume_both_view;
          [lookup_tac; do 2 f_equal
          |lookup_tac; do 2 f_equal
          |auto|eauto|].
        rewrite !list_insert_insert. intros rt7 rs7 Hrs7 Hr7.

        assert (Hip : (<[rid:=InProgress]> reqmap) !! rid =
          Some InProgress) by apply lookup_insert.
        pose proof (res_rel_publish (<[rid:=InProgress]> reqmap)
          rt7 rs7 rid ret1 Hip (conj Hrs7 Hr7))
          as [rt8 [Hrt8 [Hdone8 Hres8]]].
        eapply gsim_Assume_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        exists rt8; splits; [exact Hrt8|exact Hdone8|].
        rewrite list_insert_insert. ghcNormT. ghcNormS.

        rewrite insert_insert in Hres8.
        zprogress. gbase. eapply (CIH rt8 rs7); eauto.
        eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelpResume
          (rid, Done ret1, (None, None))))]> tl),
          _, _, _, _, (<[rid:=Done ret1]> reqmap); esplits; eauto.
        { rewrite list_fmap_insert //=. }
        { rewrite list_fmap_insert //=. }
        { eapply reqmap_rel_pend; eauto. }
        { intros i; destruct (decide (i = stid)); subst; cycle 1.
          { intros ??? Hlookup_i.
            rewrite list_lookup_insert_ne //= in Hlookup_i.
            exact (Hlookup _ _ _ _ Hlookup_i). }
          { rewrite list_lookup_insert; ii; clarify. split.
            { eapply help_rel_owner_prehelp_loop_done_owned; eauto.
              { rewrite helpee_done_owned_s_unfold.
                rewrite interp_sandbox_yield_namespace_bind interpV_tau.
                reflexivity. }
              { etrans; last apply owner_prehelp_loop_normal_t_eq.
                rewrite /owner_prehelp_loop_normal_t /HelpingOn.try_run.
                fold (HelpingOn.prehelp_step mn N_help).
                change (HelpingOn.prehelp mn N_help) with
                  (ITree.iter (HelpingOn.prehelp_step mn N_help) ()).
                rewrite prehelp_step_unfold_fun.
                rewrite ?interpV_bind ?SBRed.bind ?SRed.bind ?bind_bind.
                rewrite ?interpV_ret ?SBRed.ret ?SRed.ret ?bind_ret_l.
                rewrite ?interpV_tau ?SBRed.tau ?SRed.tau ?bind_tau.
                rewrite ?SRed.bind ?SBRed.bind ?interpV_bind ?bind_bind.
                rewrite ?SRed.ret ?SBRed.ret ?interpV_ret ?bind_ret_l.
                rewrite !SBRed.tau !interpV_tau !bind_tau.
                rewrite !SBRed.bind !interpV_bind !bind_bind.
                rewrite ?SBRed.ret ?interpV_ret ?bind_ret_l.
                apply tau_ext.
                apply tau_ext.
                apply bind_extk. intros [].
                apply bind_extk. intros oret.
                symmetry. apply interpV_bind. }
            }
            eapply thread_role_wf_owner_done_nonprehelp.
            discriminate. }
        }
      }
      { (* freeze during self job execution *)
        clear CIH2.
        intros Hmtid_self; split; first exact Hmtid_self.
        intros mtidn_t stidn_t Hmtidn_t.
        exists mtidn_t, stidn_t; split; first exact Hmtidn_t.
        intros rt5 rs5 Hrs5 Hr5.
        rewrite !list_insert_insert.
        assert (Hstn : map_Forall (const is_Some)
          ({[SchI.v_ths # ths↑; SchI.v_tid # mtidn_t↑]} +# st_ctx)).
        { eapply (map_Forall_insert_union_with _ _ SchI.v_tid)
            in Hsts as temp; revert temp.
          repeat match goal with
          | Hvalid : map_Forall _ ?a
              |- context [base.insert ?k1 (Some ?v1) ?a] =>
              state_insert_simpl k1 v1 Hvalid
          end.
          intros; eauto. }
        zprogress. gbase. eapply (CIH rt5 rs5); eauto.
        eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelpResume
          (rid, InProgress, (None, None))))]> tl),
          _, _, _, _, (<[rid:=InProgress]> reqmap); esplits; eauto.
        { rewrite list_fmap_insert //=. }
        { rewrite list_fmap_insert //=. }
        { eapply reqmap_rel_pend; eauto. }
        { intros i; destruct (decide (i = stid)); subst; cycle 1.
          { intros ??? Hlookup_i.
            rewrite list_lookup_insert_ne //= in Hlookup_i.
            pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
            split; first exact Hrel_i.
            exact (thread_role_wf_switch stid stidn_t ths i no n Hwf_i). }
          rewrite list_lookup_insert; ii; clarify. split; last done.
          eapply (help_rel_owner_helper_inprogress
            j1 N_help rid _ _ k_s
              (fun _ => tau;;
                ret <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
                  (⇓smod(∅) (tau;; HelpingOn.prehelp mn N_help;;;
                    HelpingOn.try_run mn jobs rid));;
                k_t ret)); eauto.
          { symmetry. rewrite /helpee_inprogress_s.
            rewrite {2 3}yield_namespace_unfold. symmetry.
            rewrite ?SRed.bind ?SBRed.bind ?interpV_bind ?bind_bind.
            rewrite ?SRed.bind ?SBRed.bind ?bind_bind.
            rewrite ?SRed.ret ?SBRed.ret ?interpV_ret ?bind_ret_l.
            f_equal.
            f_equal.
            f_equal.
            f_equal.
            extensionality u. destruct u.
            f_equal.
            extensionality u. destruct u.
            f_equal.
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
              rewrite ?SRed.bind ?SBRed.bind.
              rewrite ?SRed.bind ?SBRed.bind.
              rewrite /owner_helping_job_k.
              rewrite ?SRed.bind ?SBRed.bind.
              rewrite ?SRed.ret ?SBRed.ret.
              rewrite !bind_bind.
              rewrite !bind_ret_l.
              rewrite /yield_namespace_step.
              rewrite ?SRed.tau ?SBRed.tau.
              rewrite ?SRed.bind ?SBRed.bind.
              rewrite ?bind_tau ?bind_bind.
              reflexivity.
            - rewrite SRed.bind SBRed.bind.
              rewrite SRed.bind SBRed.bind.
              rewrite /owner_helping_job_k.
              rewrite ?SRed.bind ?SBRed.bind.
              rewrite ?SRed.ret ?SBRed.ret.
              rewrite !bind_bind.
              rewrite !bind_ret_l.
              symmetry.
              rewrite /yield_namespace_step.
              rewrite ?SRed.tau ?SBRed.tau.
              rewrite ?SRed.bind ?SBRed.bind.
              rewrite ?bind_tau ?bind_bind.
              reflexivity. }
          { rewrite /helper_inprogress_t. f_equal.
            etrans; first hnorm_itr.
            symmetry; etrans; first hnorm_itr.
            grind.
            rewrite !SRed.bind !SBRed.bind.
            rewrite !bind_bind.
            f_equal. extensionality u. destruct u.
            f_equal. extensionality u. destruct u.
            f_equal. extensionality r0.
            rewrite SRed.bind SBRed.bind.
            rewrite !bind_bind.
            f_equal. extensionality r1.
            rewrite !SRed.bind !SBRed.bind.
            rewrite !SRed.ret !SBRed.ret.
            rewrite !bind_bind.
            rewrite ?bind_ret_l.
            f_equal. }
          intros ret itr_s' ->.
          eapply help_rel_owner_prehelp_loop_done_owned; eauto.
        }
        { exact (conj Hrs5 Hr5). }
      }
    }
    { (* help a foreign request during prehelp *)
      assert (Hrid_help0 :
        reqmap !! rid_help = Some (Pend N_help arg_help)).
      { exact Hrid_help. }
      pose proof Hrid_help0 as Hrid_help0'.
      eapply reqmap_rel_Some_2 in Hrid_help0' as
        [stid_helpee [i_s [i_t [phase_helpee
          [incoming [outgoing Hhelpee]]]]]]; eauto.
      pose proof (Hlookup _ _ _ _ Hhelpee) as
        [Hhelpee_rel Hhelpee_wf].
      assert (Hneq : stid_helpee ≠ stid).
      { intros ->. rewrite Htid in Hhelpee. congruence. }
      assert (Hhelpee_scheduled :
        ∃ mtid_helpee ro_helpee,
          ths !! mtid_helpee = Some (stid_helpee, ro_helpee)).
      { destruct phase_helpee; simpl in Hhelpee_wf.
        - exact Hhelpee_wf.
        - destruct Hhelpee_wf as [-> _]. contradiction.
        - exact Hhelpee_wf. }
      destruct Hhelpee_scheduled as
        [mtid_helpee [ro_helpee Hthshelpee]].
      pose proof (help_rel_helpee_pending_steps phase_helpee N_help
        rid_help arg_help incoming outgoing i_s i_t Hhelpee_rel) as
        [-> Hpending].
      destruct Hpending as
        [outgoing0 phase_next k_helpee Hphase_next
          Hsource Hclaim_rel Hdone_rel
        |k_helpee Hsource
        |k_helpee Hsource|].
      2: simpl in Hhelpee_wf; destruct Hhelpee_wf as [Heq _];
        exfalso; apply Hneq; exact Heq.
      2: simpl in Hhelpee_wf; destruct Hhelpee_wf as [Heq _];
        exfalso; apply Hneq; exact Heq.
      2: simpl in Hhelpee_wf; destruct Hhelpee_wf as [Heq _];
        exfalso; apply Hneq; exact Heq.
      subst i_s.
      eapply lookup_lt_Some in Hhelpee as Hhelpeelen.

      eapply gsim_Choose_src;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      unshelve eexists.
      { exists (mtid_helpee, stid_helpee).
        rewrite /= list_lookup_fmap Hthshelpee //. }
      rewrite list_insert_insert. ghcNormS.

      eapply gsim_SPut_src;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|exact Hst1|]; s.
      rewrite list_insert_insert. ghcNormS.
      eapply (map_Forall_insert_union_with _ _ SchI.v_tid)
        in Hst1 as Hsts; revert Hsts.
      repeat match goal with
      | Hvalid : map_Forall _ ?a
          |- context [base.insert ?k1 (Some ?v1) ?a] =>
          state_insert_simpl k1 v1 Hvalid
      end.
      intros Hsts.
      eapply gsim_tau_src; auto;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
      rewrite list_insert_insert. ghcNormS.
      eapply gsim_Yield_src; auto;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
      rewrite list_insert_insert. ghcNormS.

      eapply gsim_tau_src; auto.
      { rewrite list_lookup_insert_ne //=.
        rewrite list_lookup_fmap Hhelpee /=.
        rewrite /helpee_inprogress_s; hnorm_itr. }

      ghcNormT. ghcNormS. rewrite option_Assume_sred.
      eapply gsim_option_Assume_both_view;
        [lookup_tac; do 2 f_equal
        |lookup_tac; do 2 f_equal
        |auto|eauto|].
      intros rt4 rs4 Hrs4 Hr4.
      rewrite !list_insert_insert. ghcNormT. ghcNormS.

      generalize arg_help.
      revert Hrs4 Hr4; generalize rt4 rs4; gcofix CIH2.
      clear dependent rt4 rs4.
      intros rt4 rs4 Hrs4 Hr4 arg_help2.
      rewrite unfold_iter. ghcNormT.
      eapply (gsim_Yield_tgt
        (HelpAuth (<[rid_help:=InProgress]> reqmap) ∗
         HelpRun (<[rid_help:=InProgress]> reqmap)) N_help);
        [by apply wf_src|exact WF|exact Hsts|exact Hst2
        |exact Hrs4|exact Hr4
        |by lookup_tac; s; do 2 f_equal; hnorm_itr
        |by lookup_tac; s; do 2 f_equal; hnorm_itr
        | |].
      { (* execute the foreign job *)
        rewrite !list_insert_insert.
        rewrite {1}yield_namespace_unfold.
        eapply gsim_tau_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        rewrite list_insert_insert.
        eapply gsim_Choose_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        exists None. rewrite list_insert_insert. ghcNormS. ghcNormT.

        zprogress with smj_bot smj_bot _ _.
        eapply gsim_jobs_both_view;
          try by rewrite ?length_insert ?length_fmap.
        intros rt5 rs5 [arg1|ret1] Hrs5 Hr5.
        { (* repeat *)
          eapply gsim_tau_src;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          eapply gsim_tau_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          rewrite !list_insert_insert.
          rewrite {1}unfold_iter. ghcNormS. ghcNormT.
          greplace_s; cycle 1.
          { gbase. eapply (CIH2 rt5 rs5 Hrs5 Hr5 arg1); eauto. }
          repeat f_equal; grind. }

        clear CIH2. ghcNormS. ghcNormT.
        rewrite {1}yield_namespace_unfold.
        eapply gsim_tau_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        rewrite list_insert_insert. ghcNormS.
        eapply gsim_Choose_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        exists (Some true). ghcNormS.
        rewrite list_insert_insert option_Guarantee_sred.
        eapply gsim_option_Guarantee_both_view;
          [lookup_tac; s; do 2 f_equal
          |lookup_tac; s; do 2 f_equal
          |auto|eauto|].
        intros rt6 rs6 Hrs6 Hr6. simpl. rewrite ?list_insert_insert.
        ghcNormS; rewrite lookup_empty.
        eapply gsim_tau_src; auto;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert.

        eapply gsim_Call_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr
          |rewrite list_insert_insert].
        rewrite prog_s_yield; auto using wf_src.
        rewrite /yield /SchI.yield /cfunU /fbody_trivial.
        rewrite /= bind_ret_l -interpV_bind.
        eapply gsim_tau_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr
          |rewrite list_insert_insert].
        ghcNormS.
        eapply gsim_SGet_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|apply Hsts|]; s.
        rewrite !list_insert_insert.
        match goal with
        | |- context[?st !! ?k] => state_lookup_simpl st k Hsts
        end.
        eapply gsim_tau_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        rewrite list_insert_insert.
        eapply gsim_GetTid_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert.

        eapply gsim_SGet_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
        rewrite list_insert_insert.
        match goal with
        | |- context[?st !! ?k] => state_lookup_simpl st k Hst1
        end.
        ghcNormS.
        rewrite Hthshelpee; des_ifs_safe; ss. ghcNormS.
        rewrite decide_True //. ghcNormS.
        rewrite /choose_index.
        eapply gsim_Choose_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        unshelve eexists.
        { exists (mtid, stid).
          rewrite list_lookup_fmap Hmtid //=. }
        rewrite list_insert_insert.

        eapply gsim_SPut_src; auto;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert. ghcNormS.
        eapply (map_Forall_insert_union_with _ _ SchI.v_tid)
          in Hsts as Hsts2; revert Hsts2.
        repeat match goal with
        | Hvalid : map_Forall _ ?a
            |- context [base.insert ?k1 (Some ?v1) ?a] =>
            state_insert_simpl k1 v1 Hvalid
        end.
        intros Hsts2.
        eapply gsim_tau_src; auto;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert.
        eapply gsim_Yield_src; auto;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert. ghcNormS.
        rewrite list_insert_commute //.

        eapply gsim_tau_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        ghcNormS. ghcNormT. rewrite !option_Assume_sred.
        eapply gsim_option_Assume_both_view;
          [lookup_tac; do 2 f_equal
          |lookup_tac; do 2 f_equal
          |auto|eauto|].
        rewrite !list_insert_insert. intros rt7 rs7 Hrs7 Hr7.

        assert (Hip :
          (<[rid_help:=InProgress]> reqmap) !! rid_help =
          Some InProgress) by apply lookup_insert.
        pose proof (res_rel_publish
          (<[rid_help:=InProgress]> reqmap)
          rt7 rs7 rid_help ret1 Hip (conj Hrs7 Hr7)) as
          [rt8 [Hrt8 [Hdone8 Hres8]]].
        eapply gsim_Assume_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        exists rt8; splits; [exact Hrt8|exact Hdone8|].
        rewrite list_insert_insert. ghcNormT.

        rewrite insert_insert in Hres8.
        zprogress. gbase. eapply (CIH rt8 rs7); eauto.
        set (i_helpee := ⇓cris (tau;; _)).
        eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelp
          (rid, st, (owner_incoming, None))))]>
          (<[stid_helpee := (i_helpee, i_t,
            Some (ThreadOwner phase_next
              (rid_help, Done ret1, (None, outgoing0))))]> tl)),
          mtid, stid, ths, st_ctx,
          (<[rid_help:=Done ret1]> reqmap).
        esplits;
          try match goal with
          | |- context[map_Forall _] => fail
          | |- _ => eauto
          end.
        { rewrite ?list_fmap_insert //=. }
        { rewrite ?list_fmap_insert //=.
          do 2 f_equal. rewrite list_insert_id //.
          rewrite list_lookup_fmap Hhelpee //=. }
        { eapply reqmap_rel_owner_phase.
          { rewrite list_lookup_insert_ne //=. }
          eapply reqmap_rel_pend; eauto. }
        { intros i; destruct (decide (i = stid)); subst.
          { intros ??? Hin.
            rewrite list_lookup_insert ?length_insert in Hin; ss; clarify.
            split; last done.
            assert (Hresume_owned :
              ⇓cris (x <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
                (⇓smod(∅) (𝒴@{N};;; itr_owner));; k_owner x) =
              ⇓cris (tau;;
                x <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
                  (⇓smod(∅) (yield_namespace_step N;;; itr_owner));;
                k_owner x)).
            { rewrite interpV_tau.
              rewrite SRed.bind SBRed.bind bind_bind.
              apply interp_sandbox_yield_namespace_bind. }
            rewrite Hresume_owned.
            eapply help_rel_owner_prehelp_loop_owned
              with (itr_s_before := itr_s_before).
            { exact H4. }
            { etrans; last apply owner_prehelp_loop_normal_t_eq.
              rewrite /owner_prehelp_loop_normal_t /HelpingOn.try_run.
              fold (HelpingOn.prehelp_step mn N).
              change (HelpingOn.prehelp mn N) with
                (ITree.iter (HelpingOn.prehelp_step mn N) ()).
              rewrite prehelp_step_unfold_fun.
              rewrite ?interpV_bind ?SBRed.bind ?SRed.bind ?bind_bind.
              rewrite ?interpV_ret ?SBRed.ret ?SRed.ret ?bind_ret_l.
              rewrite ?interpV_tau ?SBRed.tau ?SRed.tau ?bind_tau.
              rewrite ?SRed.bind ?SBRed.bind ?interpV_bind ?bind_bind.
              rewrite ?SRed.ret ?SBRed.ret ?interpV_ret ?bind_ret_l.
              rewrite !SBRed.tau !interpV_tau !bind_tau.
              rewrite !SBRed.bind !interpV_bind !bind_bind.
              rewrite ?SBRed.ret ?interpV_ret ?bind_ret_l.
              apply tau_ext.
              apply tau_ext.
              apply bind_extk. intros [].
              apply bind_extk. intros oret.
              symmetry. apply interpV_bind. }
            exact H9. }
          destruct (decide (i = stid_helpee)); subst.
          { intros ??? Hin.
            rewrite list_lookup_insert_ne // list_lookup_insert // in Hin.
            clarify. split.
            { eapply Hdone_rel. subst i_helpee.
              rewrite /helpee_done_s. f_equal. grind.
              repeat (etrans; first hnorm_itr;
                symmetry; etrans; first hnorm_itr; grind). }
            eapply thread_role_wf_owner_done_nonprehelp.
            exact Hphase_next. }
          intros ??? Hin. rewrite ?list_lookup_insert_ne // in Hin.
          eapply Hlookup; eauto. }
      }
      { (* freeze during foreign job execution *)
        clear CIH2.
        intros _. split.
        { rewrite list_lookup_fmap Hmtid //=. }
        intros mtidn_t stidn_t Hmtidn_t.
        exists mtidn_t, stidn_t; split; first exact Hmtidn_t.
        intros rt5 rs5 Hrs5 Hr5.
        rewrite !list_insert_insert.
        assert (Hstn : map_Forall (const is_Some)
          ({[SchI.v_ths # ths↑; SchI.v_tid # mtidn_t↑]} +# st_ctx)).
        { eapply (map_Forall_insert_union_with _ _ SchI.v_tid)
            in Hsts as temp; revert temp.
          repeat match goal with
          | Hvalid : map_Forall _ ?a
              |- context [base.insert ?k1 (Some ?v1) ?a] =>
              state_insert_simpl k1 v1 Hvalid
          end.
          intros; eauto. }
        zprogress. gbase. eapply (CIH rt5 rs5); eauto.
        eexists
          (<[stid_helpee := (_, i_t, Some (ThreadOwner phase_next
            (rid_help, InProgress,
              (Some (rid_help, arg_help2, N_help), outgoing0))))]>
            (<[stid := (_, _, Some (ThreadOwner OwnerPrehelpResume
              (rid, st,
                (owner_incoming,
                  Some (rid_help, arg_help2, N_help)))))]> tl)),
          mtidn_t, stidn_t, ths, st_ctx,
          (<[rid_help:=InProgress]> reqmap).
        esplits; try reflexivity.
        { rewrite !list_fmap_insert //=. }
        { rewrite !list_fmap_insert //=; f_equal.
          rewrite list_insert_commute //; f_equal.
          rewrite list_insert_id // list_lookup_fmap Hhelpee //=. }
        { rewrite list_insert_commute //.
          eapply (reqmap_rel_owner_pend_inprogress
            tl reqmap stid stid_helpee rid st
            rid_help N_help arg_help (arg_help2, N_help)
            _ _ _ _ OwnerPrehelp OwnerPrehelpResume
            phase_next phase_next owner_incoming outgoing0); eauto. }
        { rewrite list_insert_commute //.
          intros i; destruct (decide (i = stid)); subst; cycle 1.
          { intros ??? Hin. rewrite list_lookup_insert_ne //= in Hin.
            destruct (decide (i = stid_helpee)); subst.
            { rewrite list_lookup_insert in Hin; clarify. split.
              { eapply Hclaim_rel.
                rewrite /helpee_inprogress_s. f_equal.
                repeat (etrans; first hnorm_itr;
                  symmetry; etrans; first hnorm_itr; grind). }
              destruct phase_next; simpl.
              - eauto.
              - contradiction.
              - eauto. }
            rewrite list_lookup_insert_ne // in Hin.
            pose proof (Hlookup _ _ _ _ Hin) as [Hrel_i Hwf_i].
            split; first exact Hrel_i.
            exact (thread_role_wf_switch
              stid stidn_t ths i no n Hwf_i). }
          intros ??? Hin.
          rewrite list_lookup_insert ?length_insert //= in Hin.
          clarify. split.
          { eapply (help_rel_owner_foreign_helper_inprogress
              rid st owner_incoming N k_s
              rid_help arg_help2 N_help _
              (⇓cris (tau;;
                x <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
                  (⇓smod(∅) (yield_namespace_step N;;; itr_owner));;
                k_owner x)) _
              (fun _ => tau;;
                ret <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
                  (⇓smod(∅) (tau;; HelpingOn.prehelp mn N;;;
                    HelpingOn.try_run mn jobs rid));;
                k_t ret)).
            { exact Hforeign. }
            { match goal with
              | |- owner_helping_view _ _ _ _ _ ?before _ =>
                  replace before with itr_s_before
              end.
              { exact H4. }
              destruct Htail; inv H4.
              - symmetry.
                rewrite /owner_helping_job_itr /owner_helping_job_k.
                rewrite ?SRed.bind ?SBRed.bind ?bind_bind.
                rewrite SBRed.ret bind_ret_l.
                rewrite SRed.bind SBRed.bind bind_bind.
                etrans; last apply helpee_inprogress_resume_s_eq.
                rewrite /helpee_inprogress_resume_s.
                rewrite SBRed.bind SBRed.ret bind_ret_l.
                rewrite bind_ret_l SRed.bind.
                rewrite ?SRed.ret ?bind_ret_l.
                rewrite (SRed.bind ∅ unit unit
                  (option_Assume N) (fun _ => 𝒴@{N})).
                reflexivity.
              - symmetry.
                rewrite /owner_helping_job_itr /owner_helping_job_k.
                rewrite ?SRed.bind ?SBRed.bind ?bind_bind.
                rewrite SBRed.ret bind_ret_l.
                rewrite SRed.bind SBRed.bind bind_bind.
                etrans; last apply helpee_inprogress_resume_s_eq.
                rewrite /helpee_inprogress_resume_s.
                rewrite SBRed.bind SBRed.ret bind_ret_l.
                rewrite bind_ret_l SRed.bind.
                rewrite ?SRed.ret ?bind_ret_l.
                rewrite (SRed.bind ∅ unit unit
                  (option_Assume N) (fun _ => 𝒴@{N})).
                reflexivity.
              - symmetry. rewrite /helpee_done_s. f_equal. grind.
                repeat (etrans; first hnorm_itr;
                  symmetry; etrans; first hnorm_itr; grind). }
            { rewrite /helper_inprogress_t. f_equal.
              etrans; first hnorm_itr.
              symmetry; etrans; first hnorm_itr.
              grind.
              rewrite !SRed.bind !SBRed.bind !bind_bind.
              f_equal. extensionality u. destruct u.
              f_equal. extensionality u. destruct u.
              f_equal. extensionality r0.
              rewrite SRed.bind SBRed.bind !bind_bind.
              f_equal. extensionality r1.
              rewrite !SRed.bind !SBRed.bind.
              rewrite !SRed.ret !SBRed.ret.
              rewrite !bind_bind ?bind_ret_l.
              f_equal. }
            intros owner_state' owner_incoming'
              itr_s' itr_s_owned' Hview.
            eapply help_rel_owner_prehelp_loop_owned
              with (itr_s_before := itr_s'); eauto. }
          rewrite /thread_role_wf /=.
          destruct st; simpl.
          - exists mtid, ro_cur. exact Hmtid.
          - destruct owner_incoming; simpl; last done.
            exists mtid, ro_cur. exact Hmtid.
          - done. }
        { exact Hstn. }
        { exact Hstn. }
        { exact (conj Hrs5 Hr5). }
      }
    }
  }
  1: {
    eapply lookup_lt_Some in Htid as Htidlen.
    eapply gsim_tau_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    eapply gsim_tau_tgt;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    eapply gsim_option_Assume_both_view;
      [lookup_tac; do 2 f_equal; hnorm_itr
      |lookup_tac; do 2 f_equal; hnorm_itr
      |exact Hrs|exact Hr|].
    intros rt1 rs1 Hrs1 Hr1.
    rewrite !list_insert_insert. ghcNormS. ghcNormT.
    rewrite /HelpingOn.prehelp unfold_iter
      /HelpingOn.prehelp_step. ghcNormT.
    eapply (gsim_Yield_tgt
      (HelpAuth reqmap ∗ HelpRun reqmap) N);
      [by apply wf_src|exact WF|exact Hst1|exact Hst2
      |exact Hrs1|exact Hr1
      |by lookup_tac; s; do 2 f_equal; hnorm_itr
      |by lookup_tac; s; do 2 f_equal; hnorm_itr
      | |].
    - rewrite !list_insert_insert. ghcNormS. ghcNormT.
      eapply gsim_Choose_tgt;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|].
	      intros again. destruct again.
	      + rewrite list_insert_insert. ghcNormT.
	        eapply gsim_Choose_tgt;
	          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
	        intros selected. destruct selected.
	        * (* selected request *)
	        rewrite list_insert_insert. ghcNormT.
	        zprogress. gbase. eapply (CIH rt1 rs1); eauto.
        eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelp
          (rid, Pend N arg, (None, None))))]> tl),
          _, _, _, _, reqmap; ss; esplits; eauto.
        { rewrite list_fmap_insert //=. }
        { rewrite list_fmap_insert //=. }
        { eapply reqmap_rel_id; eauto. }
        { intros i; destruct (decide (i = stid)); subst; cycle 1.
          { intros ??? Hlookup_i.
            rewrite list_lookup_insert_ne //= in Hlookup_i.
            exact (Hlookup _ _ _ _ Hlookup_i). }
          rewrite list_lookup_insert; ii; clarify. split.
          { eapply help_rel_owner_prehelp_help_owned
              with (itr_s_before := helpee_inprogress_s N arg k_s)
                (itr_s_owned := helpee_inprogress_owned_s N arg k_s).
            { apply owner_helping_pend. }
            { rewrite /helpee_inprogress_owned_s
                yield_namespace_unfold /yield_namespace_step.
              rewrite !SRed.bind !SBRed.bind !interpV_bind !bind_bind.
              apply bind_extk. intros u. destruct u.
              apply bind_extk. intros lr. destruct lr as [arg1|ret].
              all: rewrite !SRed.bind !SBRed.bind !interpV_bind !bind_bind.
              all: apply bind_extk; intros r0.
              all: rewrite !SRed.bind !SBRed.bind !interpV_bind !bind_bind.
              all: rewrite !SRed.ret !SBRed.ret !interpV_ret !bind_ret_l.
              all: reflexivity. }
            { rewrite /owner_prehelp_help_t. f_equal.
              fold (HelpingOn.prehelp_step mn N).
              change (HelpingOn.prehelp mn N) with
                (ITree.iter (HelpingOn.prehelp_step mn N) ()).
              rewrite !SRed.bind !SBRed.bind ?SRed.ret ?SBRed.ret
                ?bind_ret_l !bind_bind.
              rewrite SRed.call SBRed.tau.
              change (SModTr.HoareCall
                (∅.1 !! funid (Helping.help mn)) None
                (Helping.help mn) N↑) with
                ((trigger (Call (Helping.help mn) N↑)) :
                  itree crisE Any.t).
              rewrite bind_tau.
              f_equal. f_equal.
              etrans; first hnorm_itr.
              symmetry; etrans; first hnorm_itr.
              f_equal. extensionality r0.
              rewrite SBRed.ret bind_ret_l.
              etrans; first hnorm_itr.
              symmetry; etrans; first hnorm_itr.
              rewrite /HelpingOn.try_run.
              rewrite !SRed.bind !SBRed.bind ?SRed.ret ?SBRed.ret
                ?bind_ret_l !bind_bind.
              rewrite ?bind_ret_l.
              reflexivity. }
	            exact H8. }
	          exact Hwf. }
	        { exact (conj Hrs1 Hr1). }
	        * (* no selected request *)
	          rewrite list_insert_insert.
	          zprogress. gbase. eapply (CIH rt1 rs1); eauto.
	          eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelp
	            (rid, Pend N arg, (None, None))))]> tl),
	            _, _, _, _, reqmap; ss; esplits; eauto.
	          { rewrite list_fmap_insert //=. }
	          { rewrite list_fmap_insert //=. }
	          { eapply reqmap_rel_id; eauto. }
	          { intros i; destruct (decide (i = stid)); subst; cycle 1.
	            { intros ??? Hlookup_i.
	              rewrite list_lookup_insert_ne //= in Hlookup_i.
	              exact (Hlookup _ _ _ _ Hlookup_i). }
	            rewrite list_lookup_insert; ii; clarify. split.
	            { match goal with
	              | |- help_rel ?itr_s _ _ =>
	                  assert (Howned :
	                    helpee_inprogress_owned_s N arg k_s = itr_s) by
	                    (rewrite /helpee_inprogress_owned_s
	                      yield_namespace_unfold /yield_namespace_step;
	                      rewrite !SRed.bind !SBRed.bind !interpV_bind
	                        !bind_bind;
	                      apply bind_extk; intros u; destruct u;
	                      apply bind_extk; intros lr;
	                      destruct lr as [arg1|ret];
	                      rewrite !SRed.bind !SBRed.bind !interpV_bind
	                        !bind_bind;
	                      apply bind_extk; intros r0;
	                      rewrite !SRed.bind !SBRed.bind !interpV_bind
	                        !bind_bind;
	                      rewrite !SRed.ret !SBRed.ret !interpV_ret
	                        !bind_ret_l;
	                      reflexivity);
	                  rewrite -Howned
	              end.
	              eapply help_rel_owner_prehelp_loop_owned
	                with (itr_s_before := helpee_inprogress_s N arg k_s).
	              { apply owner_helping_pend. }
	              { etrans; last apply owner_prehelp_loop_normal_t_eq.
	                rewrite /owner_prehelp_loop_normal_t
	                  /HelpingOn.try_run.
	                fold (HelpingOn.prehelp_step mn N).
	                change (HelpingOn.prehelp mn N) with
	                  (ITree.iter (HelpingOn.prehelp_step mn N) ()).
	                rewrite prehelp_step_unfold_fun.
	                rewrite ?interpV_bind ?SBRed.bind ?SRed.bind ?bind_bind.
	                rewrite ?interpV_ret ?SBRed.ret ?SRed.ret ?bind_ret_l.
	                rewrite ?interpV_tau ?SBRed.tau ?SRed.tau ?bind_tau.
	                rewrite ?SRed.bind ?SBRed.bind ?interpV_bind ?bind_bind.
	                rewrite ?SRed.ret ?SBRed.ret ?interpV_ret ?bind_ret_l.
	                rewrite !SBRed.tau !interpV_tau !bind_tau.
	                rewrite SRed.tau SBRed.tau interpV_tau bind_tau.
	                rewrite SRed.ret SBRed.ret interpV_ret bind_ret_l.
	                rewrite ?SBRed.ret ?interpV_ret ?bind_ret_l.
	                apply tau_ext.
	                rewrite SRed.tau SBRed.tau interpV_tau bind_tau.
	                apply tau_ext.
	                apply bind_extk. intros [].
	                apply bind_extk. intros oret.
	                symmetry. apply interpV_bind. }
	              exact H8. }
	            exact Hwf. }
	          { exact (conj Hrs1 Hr1). }
	      + rewrite list_insert_insert. ghcNormT.
        rewrite /HelpingOn.try_run.

        eapply gsim_Choose_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros [ret0|]; rewrite list_insert_insert; ghcNormT.
        { eapply gsim_Guarantee_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros rt2 [Hrt2 Hupd].
          pose proof (res_rel_observe reqmap rt1 rs1 rid ret0 rt2
            (conj Hrs1 Hr1) Hupd) as [Hdone _].
          eapply reqmap_rel_Some in Hreqmap as Hpending; eauto.
          congruence. }
        eapply gsim_Choose_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros N2; rewrite list_insert_insert; ghcNormT.
        eapply gsim_Choose_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros arg2; rewrite list_insert_insert; ghcNormT.
        eapply gsim_Guarantee_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros rt2 [Hrt2 Hupd].
        pose proof (res_rel_claim reqmap rt1 rs1 rid N2 arg2 rt2
          (conj Hrs1 Hr1) Hupd) as [Hpend Hres2].
        eapply reqmap_rel_Some in Hreqmap as Hpending; eauto.
        rewrite Hpending in Hpend.
        injection Hpend as HN Harg. subst N2. subst arg2.
        rewrite list_insert_insert. ghcNormT.
        pose proof Hres2 as [Hrs2 Hr2].

        generalize arg at 1 2.
        revert Hrs2 Hr2; generalize rt2 rs1.
        gcofix CIH2.
        clear dependent rt2.
        intros rt2 rs2 Hrs2 Hr2 j1. zprogress.
        rewrite unfold_iter.
        eapply gsim_Yield_tgt; eauto using wf_src;
          (try by lookup_tac; s; do 2 f_equal; hnorm_itr).
        { rewrite !list_insert_insert. ghcNormT.
          rewrite {1}yield_namespace_unfold.
          eapply gsim_tau_src;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          rewrite list_insert_insert.
          eapply gsim_Choose_src;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          exists None. rewrite list_insert_insert. ghcNormS.
          zprogress with smj_bot smj_bot _ _.
          eapply gsim_jobs_both_view; rewrite ?length_fmap //.
          intros rt3 rs3 [j2|ret1] Hrs3 Hr3.
          { eapply gsim_tau_src;
              [lookup_tac; s; do 2 f_equal; hnorm_itr|].
            eapply gsim_tau_tgt;
              [lookup_tac; s; do 2 f_equal; hnorm_itr|].
            rewrite !list_insert_insert.
            rewrite {1}unfold_iter. ghcNormS.
            greplace_s; cycle 1.
            { gbase. eapply (CIH2 rt3 rs3 Hrs3 Hr3 j2); eauto. }
            repeat f_equal.
            symmetry. rewrite bind_bind. reflexivity. }

          clear CIH2.
          rewrite {1}yield_namespace_unfold.
          eapply gsim_tau_src;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          rewrite list_insert_insert.
          eapply gsim_Choose_src;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          exists None. rewrite list_insert_insert. ghcNormS.

          ghcNormT.
          assert (Hip : (<[rid:=InProgress]> reqmap) !! rid =
            Some InProgress) by apply lookup_insert.
          pose proof (res_rel_publish (<[rid:=InProgress]> reqmap)
            rt3 rs3 rid ret1 Hip (conj Hrs3 Hr3)) as
            [rt4 [Hrt4 [Hupd4 Hres4]]].
          rewrite insert_insert in Hres4.
          eapply gsim_Assume_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          exists rt4; splits; [exact Hrt4|exact Hupd4|].
          rewrite list_insert_insert. ghcNormT.

          gbase. eapply (CIH rt4 rs3); eauto.
          eexists (<[stid := (_, _, None)]> tl), _, _, _, _,
            (<[rid:=Done ret1]> reqmap); ss; esplits; eauto.
          { rewrite list_fmap_insert //=. }
          { rewrite list_fmap_insert //=. }
          { eapply reqmap_rel_done_2; eauto. }
          { intros i; destruct (decide (i = stid)); subst; cycle 1.
            { intros ??? Hlookup_i.
              rewrite list_lookup_insert_ne //= in Hlookup_i.
              exact (Hlookup _ _ _ _ Hlookup_i). }
            rewrite list_lookup_insert; ii; clarify. }
        }

        intros Hmtid; split; first done.
        intros mtidn_t stidn_t Hmtidn_t.
        exists mtidn_t, stidn_t; split; first done.
        intros rtf rsf Hrsf Hrf.
        rewrite !list_insert_insert. ghcNormS; ghcNormT.
        eapply map_Forall_insert_union_with with (k := SchI.v_tid)
          in Hst1 as Hsts2; revert Hsts2.
        repeat match goal with
        | Hvalid : map_Forall _ ?a
            |- context [base.insert ?k1 (Some ?v1) ?a] =>
            state_insert_simpl k1 v1 Hvalid
        end.
        intros Hsts2. pose proof Hsts2 as Hstt4.
        zprogress. gbase. eapply (CIH rtf rsf); eauto.
        eexists (<[stid := (_, _, Some (ThreadOwner OwnerActive
          (rid, InProgress, (None, None))))]> tl),
          _, _, _, _, (<[rid:=InProgress]> reqmap); esplits; eauto.
        { rewrite list_fmap_insert //=. }
        { rewrite list_fmap_insert //=. }
        { eapply reqmap_rel_pend; eauto. }
        { intros i; destruct (decide (i = stid)); subst; cycle 1.
          { intros ??? Hlookup_i.
            rewrite list_lookup_insert_ne //= in Hlookup_i.
            pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
            split; first exact Hrel_i.
            exact (thread_role_wf_switch
              stid stidn_t ths i no n Hwf_i). }
          rewrite list_lookup_insert; ii; clarify. split.
          { eapply (help_rel_job_loop j1 N); eauto.
            { rewrite /helpee_inprogress_s. f_equal.
              repeat (etrans; first hnorm_itr; symmetry;
                etrans; first hnorm_itr; grind). }
            { rewrite /helpee_inprogress_t. f_equal.
              repeat (etrans; first hnorm_itr; symmetry;
                etrans; first hnorm_itr; grind). } }
          done. }
        { exact (conj Hrsf Hrf). }

    - intros Hmtid; split; first done.
        intros mtidn_t stidn_t Hmtidn_t.
        exists mtidn_t, stidn_t; split; first done.
        intros rtp rsp Hrsfreeze Hrfreeze.
        rewrite !list_insert_insert. ghcNormS; ghcNormT.
        eapply map_Forall_insert_union_with with (k := SchI.v_tid)
          in Hst1 as Hsts; revert Hsts.
        repeat match goal with
        | Hvalid : map_Forall _ ?a
            |- context [base.insert ?k1 (Some ?v1) ?a] =>
            state_insert_simpl k1 v1 Hvalid
        end.
        intros Hsts. pose proof Hsts as Hstt.
        zprogress. gbase. eapply (CIH rtp rsp); eauto.
        eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelpResume
          (rid, Pend N arg, (None, None))))]> tl),
          _, _, _, _, reqmap; esplits; eauto.
        { rewrite list_fmap_insert //=. }
        { rewrite list_fmap_insert //=. }
        { eapply reqmap_rel_owner_phase; eauto. }
        { intros i; destruct (decide (i = stid)); subst; cycle 1.
          { intros ??? Hlookup_i.
            rewrite list_lookup_insert_ne //= in Hlookup_i.
            pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
            split; first exact Hrel_i.
            exact (thread_role_wf_switch
              stid stidn_t ths i no n Hwf_i). }
          rewrite list_lookup_insert; ii; clarify. split.
          { eapply help_rel_owner_prehelp_resume; eauto.
            { rewrite /helpee_inprogress_s. f_equal.
              repeat (etrans; first hnorm_itr; symmetry;
                etrans; first hnorm_itr; grind). }
            { rewrite /owner_prehelp_resume_t. f_equal.
              fold (HelpingOn.prehelp_step mn N).
              change (HelpingOn.prehelp mn N) with
                (ITree.iter (HelpingOn.prehelp_step mn N) ()).
              rewrite !SRed.bind !SBRed.bind ?SRed.ret ?SBRed.ret
                ?bind_ret_l !bind_bind.
              reflexivity. } }
          apply list_lookup_fmap_Some in Hmtid as [[? ?] [? ?]]; clarify.
          rewrite /thread_role_wf /=. esplits; eauto. }
        { exact (conj Hrsfreeze Hrfreeze). }
  }
  2: {
    eapply lookup_lt_Some in Htid as Htidlen.
    eapply gsim_tau_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    eapply gsim_tau_tgt;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    eapply gsim_option_Assume_both_view;
      [lookup_tac; do 2 f_equal; hnorm_itr
      |lookup_tac; do 2 f_equal; hnorm_itr
      |exact Hrs|exact Hr|].
    intros rt1 rs1 Hrs1 Hr1.
    rewrite !list_insert_insert. ghcNormS. ghcNormT.
    generalize arg at 1 2.
    revert Hrs1 Hr1; generalize rt1 rs1.
    gcofix CIH2.
    clear dependent rt1 rs1.
    intros rt1 rs1 Hrs1 Hr1 arg1. zprogress.
    eapply (gsim_Yield_tgt
      (HelpAuth reqmap ∗ HelpRun reqmap) N);
      [by apply wf_src|exact WF|exact Hst1|exact Hst2
      |exact Hrs1|exact Hr1
      |by lookup_tac; s; do 2 f_equal; hnorm_itr
      |by lookup_tac; s; do 2 f_equal; hnorm_itr
      | |].
    - rewrite !list_insert_insert. ghcNormT.
      rewrite {1}yield_namespace_unfold.
      eapply gsim_tau_src;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
      rewrite list_insert_insert.
      eapply gsim_Choose_src;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
      exists None. rewrite list_insert_insert. ghcNormS.
      zprogress with smj_bot smj_bot _ _.
      eapply gsim_jobs_both_view; rewrite ?length_fmap //.
      intros rt2 rs2 [arg2|ret] Hrs2 Hr2.
      + eapply gsim_tau_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        eapply gsim_tau_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        rewrite !list_insert_insert.
        rewrite {1 2}unfold_iter. ghcNormS. ghcNormT.
        greplace_s; cycle 1.
        { greplace_t; cycle 1.
          { gbase. eapply (CIH2 rt2 rs2 Hrs2 Hr2 arg2); eauto. }
          repeat f_equal; grind. }
        repeat f_equal; grind.
      + clear CIH2. ghcNormS. ghcNormT.
        rewrite {1}yield_namespace_unfold.
        eapply gsim_tau_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        rewrite list_insert_insert. ghcNormS.
        eapply gsim_Choose_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        exists (Some true). rewrite list_insert_insert. ghcNormS.
        rewrite option_Guarantee_sred.
        eapply gsim_option_Guarantee_both_view;
          [lookup_tac; s; do 2 f_equal
          |lookup_tac; s; do 2 f_equal
          |exact Hrs2|exact Hr2|].
        intros rt3 rs3 Hrs3 Hr3.
        simpl. rewrite ?list_insert_insert.
        ghcNormS. rewrite lookup_empty.
        eapply gsim_tau_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert.

        eapply gsim_Call_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr
          |rewrite list_insert_insert].
        rewrite prog_s_yield; auto using wf_src.
        rewrite /yield /SchI.yield /cfunU /fbody_trivial.
        rewrite /= bind_ret_l -interpV_bind.
        eapply gsim_tau_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr
          |rewrite list_insert_insert].
        ghcNormS.
        eapply gsim_SGet_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|exact Hst1|]; s.
        rewrite !list_insert_insert.
        match goal with
        | |- context[?st0 !! ?key] => state_lookup_simpl st0 key Hst1
        end.
        eapply gsim_tau_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        rewrite list_insert_insert.
        eapply gsim_GetTid_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert.

        eapply gsim_SGet_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|exact Hst1|]; s.
        rewrite list_insert_insert.
        match goal with
        | |- context[?st0 !! ?key] => state_lookup_simpl st0 key Hst1
        end.
        ghcNormS.
        destruct (ths !! mtid) as [[stid_cur ro_cur]|] eqn : Hmtid;
          ss; cycle 1.
        { rewrite Hmtid. ghcNormS.
          eapply gsim_Take_src;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss. }
        rewrite Hmtid. ghcNormS.
        case_decide; [subst stid_cur|]; cycle 1.
        { ghcNormS.
          eapply gsim_Take_src;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss. }
        rewrite /choose_index. ghcNormS.
        eapply gsim_Choose_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        unshelve eexists.
        { exists (mtid, stid).
          rewrite /= list_lookup_fmap Hmtid //=. }
        rewrite list_insert_insert.

        eapply gsim_SPut_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|exact Hst1|]; s.
        rewrite list_insert_insert. ghcNormS.
        eapply (map_Forall_insert_union_with _ _ SchI.v_tid)
          in Hst1 as Hsts; revert Hsts.
        repeat match goal with
        | Hvalid : map_Forall _ ?a
            |- context [base.insert ?k1 (Some ?v1) ?a] =>
            state_insert_simpl k1 v1 Hvalid
        end.
        intros Hsts.
        eapply gsim_tau_src; auto;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert.
        eapply gsim_Yield_src; auto;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert. ghcNormS.

        eapply gsim_tau_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        ghcNormS. ghcNormT. rewrite !option_Assume_sred.
        eapply gsim_option_Assume_both_view;
          [lookup_tac; do 2 f_equal
          |lookup_tac; do 2 f_equal
          |auto|eauto|].
        rewrite !list_insert_insert. intros rt4 rs4 Hrs4 Hr4.

        assert (Hip : reqmap !! rid = Some InProgress).
        { eapply reqmap_rel_Some; eauto. }
        pose proof (res_rel_publish reqmap rt4 rs4 rid ret Hip
          (conj Hrs4 Hr4)) as [rt5 [Hrt5 [Hdone5 Hres5]]].
        eapply gsim_Assume_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        exists rt5; splits; [exact Hrt5|exact Hdone5|].
        rewrite list_insert_insert. ghcNormT. ghcNormS.

        zprogress. gbase. eapply (CIH rt5 rs4); eauto.
        eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelpResume
          (rid, Done ret, (None, None))))]> tl),
          _, _, _, _, (<[rid:=Done ret]> reqmap); esplits; eauto.
        { rewrite list_fmap_insert //=. }
        { rewrite list_fmap_insert //=. }
        { set (tlp :=
              <[stid := (helpee_inprogress_s N arg1 ktr_s,
                helper_inprogress_t N N arg1 rid ktr_t,
                Some (ThreadOwner OwnerPrehelpResume
                  (rid, Pend N arg1, (None, None))))]> tl).
          assert (Hrelpend : reqmap_rel tlp
            (<[rid:=Pend N arg1]> reqmap)).
          { subst tlp. eapply reqmap_rel_inprogress_pend; eauto. }
          assert (Hlookupp : tlp !! stid = Some
            (helpee_inprogress_s N arg1 ktr_s,
             helper_inprogress_t N N arg1 rid ktr_t,
             Some (ThreadOwner OwnerPrehelpResume
               (rid, Pend N arg1, (None, None))))).
          { subst tlp. rewrite list_lookup_insert //=. }
          subst tlp.
          match goal with
          | |- reqmap_rel (<[stid := (?es_done, _)]> tl) _ =>
              pose proof (reqmap_rel_pend
                (<[stid := (helpee_inprogress_s N arg1 ktr_s,
                  helper_inprogress_t N N arg1 rid ktr_t,
                  Some (ThreadOwner OwnerPrehelpResume
                    (rid, Pend N arg1, (None, None))))]> tl)
                (<[rid:=Pend N arg1]> reqmap) stid
                (helpee_inprogress_s N arg1 ktr_s,
                  helper_inprogress_t N N arg1 rid ktr_t)
                es_done rid (Done ret) N arg1 None
                OwnerPrehelpResume OwnerPrehelpResume
                Hlookupp Hrelpend) as Hfinal;
              rewrite list_insert_insert insert_insert in Hfinal;
              exact Hfinal
          end. }
        { intros i; destruct (decide (i = stid)); subst; cycle 1.
          { intros ??? Hlookup_i.
            rewrite list_lookup_insert_ne //= in Hlookup_i.
            exact (Hlookup _ _ _ _ Hlookup_i). }
          rewrite list_lookup_insert; ii; clarify. split.
          { eapply H8.
            rewrite helpee_done_owned_s_unfold.
            rewrite interp_sandbox_yield_namespace_bind interpV_tau.
            apply tau_ext.
            rewrite !SRed.bind !SBRed.bind !interpV_bind !bind_bind.
            rewrite !SRed.ret !SBRed.ret !interpV_ret !bind_ret_l.
            reflexivity. }
          eapply thread_role_wf_owner_done_nonprehelp.
          discriminate. }
    - clear CIH2.
      intros Hmtid_self; split; first exact Hmtid_self.
      intros mtidn_t stidn_t Hmtidn_t.
      exists mtidn_t, stidn_t; split; first exact Hmtidn_t.
      intros rt5 rs5 Hrs5 Hr5.
      rewrite !list_insert_insert.
      assert (Hstn : map_Forall (const is_Some)
        ({[SchI.v_ths # ths↑; SchI.v_tid # mtidn_t↑]} +# st_ctx)).
      { eapply (map_Forall_insert_union_with _ _ SchI.v_tid)
          in Hst1 as temp; revert temp.
        repeat match goal with
        | Hvalid : map_Forall _ ?a
            |- context [base.insert ?k1 (Some ?v1) ?a] =>
            state_insert_simpl k1 v1 Hvalid
        end.
        intros; eauto. }
      zprogress. gbase. eapply (CIH rt5 rs5); eauto.
      eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelpResume
        (rid, InProgress, (None, None))))]> tl),
        _, _, _, _, reqmap; esplits; eauto.
      { rewrite list_fmap_insert //=. }
      { rewrite list_fmap_insert //=. }
      { eapply reqmap_rel_id; eauto. }
      { intros i; destruct (decide (i = stid)); subst; cycle 1.
        { intros ??? Hlookup_i.
          rewrite list_lookup_insert_ne //= in Hlookup_i.
          pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
          split; first exact Hrel_i.
          exact (thread_role_wf_switch stid stidn_t ths i no n Hwf_i). }
        rewrite list_lookup_insert; ii; clarify. split; last done.
        eapply (help_rel_owner_helper_inprogress
          arg1 N rid _ _ ktr_s ktr_t); eauto.
        { rewrite /helpee_inprogress_s. f_equal.
          repeat (etrans; first hnorm_itr;
            symmetry; etrans; first hnorm_itr; grind). }
        { rewrite /helper_inprogress_t. f_equal.
          repeat (etrans; first hnorm_itr;
            symmetry; etrans; first hnorm_itr; grind). } }
      { exact (conj Hrs5 Hr5). }
  }
  1: {
    eapply lookup_lt_Some in Htid as Htidlen.
    pose proof H6 as Howned.
    eapply owner_helping_view_owned_unfold in Howned as
      [A_owner [itr_owner [k_owner [Howned Htail]]]].
    assert (Hyield : itr_src =
      ⇓cris (
        ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
          (⇓smod(∅) 𝒴@{N});;;
        x <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true)
          (⇓smod(∅) itr_owner);;
        k_owner x)).
    { rewrite Howned interpV_tau. symmetry.
      apply interp_sandbox_yield_namespace_bind. }
    rewrite Hyield in Htid.
    eapply gsim_tau_tgt;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    ghcNormT.
    rewrite /HelpingOn.prehelp unfold_iter
      /HelpingOn.prehelp_step. ghcNormT.
    eapply gsim_tau_tgt;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    rewrite list_insert_insert. ghcNormT.
    eapply (gsim_Yield_tgt
      (HelpAuth reqmap ∗ HelpRun reqmap) N);
      [by apply wf_src|exact WF|exact Hst1|exact Hst2
      |exact Hrs|exact Hr
      |by lookup_tac; s; do 2 f_equal; hnorm_itr
      |by lookup_tac; s; do 2 f_equal; hnorm_itr
      | |].
    - rewrite !list_insert_insert. ghcNormS. ghcNormT.
      eapply gsim_Choose_tgt;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|].
	      intros again. destruct again.
	      + rewrite list_insert_insert. ghcNormT.
	        eapply gsim_Choose_tgt;
	          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
	        intros selected. destruct selected.
	        * (* selected request *)
	        rewrite list_insert_insert. ghcNormT.
	        zprogress. gbase. eapply (CIH rt rs); eauto.
        eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelp
          (rid, st, (owner_incoming, None))))]> tl),
          _, _, _, _, reqmap; esplits; eauto.
        { rewrite list_fmap_insert //=. }
        { rewrite list_fmap_insert //=. }
        { eapply reqmap_rel_id; eauto. }
        { intros i; destruct (decide (i = stid)); subst; cycle 1.
          { intros ??? Hlookup_i.
            rewrite list_lookup_insert_ne //= in Hlookup_i.
            exact (Hlookup _ _ _ _ Hlookup_i). }
          rewrite list_lookup_insert; ii; clarify. split.
          { eapply help_rel_owner_prehelp_help_owned
              with (itr_s_before := itr_s_before).
            { exact H6. }
            { exact Hyield. }
            { rewrite /owner_prehelp_help_t. f_equal.
              fold (HelpingOn.prehelp_step mn N).
              change (HelpingOn.prehelp mn N) with
                (ITree.iter (HelpingOn.prehelp_step mn N) ()).
              rewrite !SRed.bind !SBRed.bind ?SRed.ret ?SBRed.ret
                ?bind_ret_l !bind_bind.
              rewrite SRed.call SBRed.tau.
              change (SModTr.HoareCall
                (∅.1 !! funid (Helping.help mn)) None
                (Helping.help mn) N↑) with
                ((trigger (Call (Helping.help mn) N↑)) :
                  itree crisE Any.t).
              rewrite bind_tau.
              f_equal. f_equal.
              etrans; first hnorm_itr.
              symmetry; etrans; first hnorm_itr.
              f_equal. extensionality r0.
              rewrite SBRed.ret bind_ret_l.
              etrans; first hnorm_itr.
              symmetry; etrans; first hnorm_itr.
              rewrite /HelpingOn.try_run.
              rewrite !SRed.bind !SBRed.bind ?SRed.ret ?SBRed.ret
                ?bind_ret_l !bind_bind.
              rewrite ?bind_ret_l.
              reflexivity. }
	            exact H8. }
	          exact Hwf. }
	        * (* no selected request *)
	          rewrite list_insert_insert.
	          zprogress. gbase. eapply (CIH rt rs); eauto.
	          eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelp
	            (rid, st, (owner_incoming, None))))]> tl),
	            _, _, _, _, reqmap; esplits; eauto.
	          { rewrite list_fmap_insert //=. }
	          { rewrite list_fmap_insert //=. }
	          { eapply reqmap_rel_id; eauto. }
	          { intros i; destruct (decide (i = stid)); subst; cycle 1.
	            { intros ??? Hlookup_i.
	              rewrite list_lookup_insert_ne //= in Hlookup_i.
	              exact (Hlookup _ _ _ _ Hlookup_i). }
	            rewrite list_lookup_insert; ii; clarify. split.
	            { match type of Hyield with
	              | ?itr_owned = _ =>
	                  match goal with
	                  | |- help_rel ?itr_s _ _ =>
	                      assert (Howned_current : itr_owned = itr_s) by
	                        exact Hyield;
	                      rewrite -Howned_current
	                  end
	              end.
	              eapply help_rel_owner_prehelp_loop_owned
	                with (itr_s_before := itr_s_before).
	              { exact H6. }
	              { etrans; last apply owner_prehelp_loop_normal_t_eq.
	                rewrite /owner_prehelp_loop_normal_t
	                  /HelpingOn.try_run.
	                fold (HelpingOn.prehelp_step mn N).
	                change (HelpingOn.prehelp mn N) with
	                  (ITree.iter (HelpingOn.prehelp_step mn N) ()).
	                rewrite prehelp_step_unfold_fun.
	                rewrite ?interpV_bind ?SBRed.bind ?SRed.bind ?bind_bind.
	                rewrite ?interpV_ret ?SBRed.ret ?SRed.ret ?bind_ret_l.
	                rewrite ?interpV_tau ?SBRed.tau ?SRed.tau ?bind_tau.
	                rewrite ?SRed.bind ?SBRed.bind ?interpV_bind ?bind_bind.
	                rewrite ?SRed.ret ?SBRed.ret ?interpV_ret ?bind_ret_l.
	                rewrite !SBRed.tau !interpV_tau !bind_tau.
	                rewrite SRed.tau SBRed.tau interpV_tau bind_tau.
	                rewrite SRed.ret SBRed.ret interpV_ret bind_ret_l.
	                rewrite ?SBRed.ret ?interpV_ret ?bind_ret_l.
	                apply tau_ext.
	                rewrite SBRed.bind interpV_bind bind_bind.
	                rewrite SRed.tau SBRed.tau interpV_tau bind_tau.
	                apply tau_ext.
	                apply bind_extk. intros [].
	                rewrite SBRed.bind interpV_bind bind_bind.
	                apply bind_extk. intros oret.
	                symmetry. apply interpV_bind. }
	              exact H8. }
	            exact Hwf. }
	      + rewrite list_insert_insert. ghcNormT.
	        rewrite /HelpingOn.try_run. ghcNormT.
	        destruct Htail.
        * eapply gsim_Choose_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros [ret0|]; rewrite list_insert_insert; ghcNormT.
          { eapply gsim_Guarantee_tgt;
              [lookup_tac; s; do 2 f_equal; hnorm_itr|].
            intros rt2 [Hrt2 Hupd].
            pose proof (res_rel_observe reqmap rt rs rid ret0 rt2
              (conj Hrs Hr) Hupd) as [Hdone _].
            eapply reqmap_rel_Some in Hreqmap as Hpending; eauto.
            congruence. }
          eapply gsim_Choose_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros N2; rewrite list_insert_insert; ghcNormT.
          eapply gsim_Choose_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros arg2; rewrite list_insert_insert; ghcNormT.
          eapply gsim_Guarantee_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros rt2 [Hrt2 Hupd].
          pose proof (res_rel_claim reqmap rt rs rid N2 arg2 rt2
            (conj Hrs Hr) Hupd) as [Hpend Hres2].
          eapply reqmap_rel_Some in Hreqmap as Hpending; eauto.
          rewrite Hpending in Hpend.
          injection Hpend as HN Harg. subst N2. subst arg2.
          rewrite list_insert_insert. ghcNormT.
          pose proof Hres2 as [Hrs2 Hr2].
          rewrite /owner_helping_job_itr.
          generalize arg at 1 2.
          revert Hrs2 Hr2; generalize rt2 rs.
          gcofix CIH2.
          clear dependent rt2.
          intros rt2 rs2 Hrs2 Hr2 j1. zprogress.
          rewrite unfold_iter. ghcNormT.
          eapply (gsim_Yield_tgt
            (HelpAuth (<[rid:=InProgress]> reqmap) ∗
              HelpRun (<[rid:=InProgress]> reqmap)) N);
            [by apply wf_src|exact WF|exact Hst1|exact Hst2
            |exact Hrs2|exact Hr2
            |by lookup_tac; s; do 2 f_equal; hnorm_itr
            |by lookup_tac; s; do 2 f_equal; hnorm_itr
            | |].
          { rewrite !list_insert_insert. ghcNormT.
            rewrite {1}yield_namespace_unfold.
            eapply gsim_tau_src;
              [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
            rewrite list_insert_insert.
            eapply gsim_Choose_src;
              [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
            exists None. rewrite list_insert_insert. ghcNormS.
            zprogress with smj_bot smj_bot _ _.
            eapply gsim_jobs_both_view; rewrite ?length_fmap //.
            intros rt3 rs3 [j2|ret1] Hrs3 Hr3.
            - eapply gsim_tau_src;
                [lookup_tac; s; do 2 f_equal; hnorm_itr|].
              eapply gsim_tau_tgt;
                [lookup_tac; s; do 2 f_equal; hnorm_itr|].
              rewrite !list_insert_insert.
              rewrite {1}unfold_iter. ghcNormS. ghcNormT.
              greplace_s; cycle 1.
              { greplace_t; cycle 1.
                { gbase. eapply (CIH2 rt3 rs3 Hrs3 Hr3 j2); eauto. }
                repeat f_equal; grind. }
              repeat f_equal; grind.
              symmetry.
              rewrite yield_namespace_unfold /yield_namespace_step.
              rewrite !SRed.bind !SBRed.bind !bind_bind.
              rewrite SRed.tau SBRed.tau bind_tau.
              rewrite SRed.bind SBRed.bind bind_bind.
              reflexivity.
            - clear CIH2.
              ghcNormS. ghcNormT.
              rewrite /owner_helping_job_k. ghcNormS.
              eapply gsim_tau_src;
                [lookup_tac; s; do 2 f_equal; hnorm_itr|].
              rewrite list_insert_insert /yield_namespace_step. ghcNormS.
              eapply gsim_Choose_src;
                [lookup_tac; s; do 2 f_equal; hnorm_itr|].
              exists None. rewrite list_insert_insert. ghcNormS. ghcNormT.

              assert (Hip : (<[rid:=InProgress]> reqmap) !! rid =
                Some InProgress) by apply lookup_insert.
              pose proof (res_rel_publish (<[rid:=InProgress]> reqmap)
                rt3 rs3 rid ret1 Hip (conj Hrs3 Hr3)) as
                [rt4 [Hrt4 [Hupd4 Hres4]]].
              rewrite insert_insert in Hres4.
              eapply gsim_Assume_tgt;
                [lookup_tac; s; do 2 f_equal; hnorm_itr|].
              exists rt4; splits; [exact Hrt4|exact Hupd4|].
              rewrite list_insert_insert. ghcNormT. ghcNormS.

              zprogress. gbase. eapply (CIH rt4 rs3); eauto.
              eexists (<[stid := (_, _, None)]> tl), _, _, _, _,
                (<[rid:=Done ret1]> reqmap); esplits; eauto.
              { rewrite list_fmap_insert //=. }
              { rewrite list_fmap_insert //=. }
              { eapply reqmap_rel_done_2; eauto. }
              { intros i; destruct (decide (i = stid)); subst; cycle 1.
                { intros ??? Hlookup_i.
                  rewrite list_lookup_insert_ne //= in Hlookup_i.
                  exact (Hlookup _ _ _ _ Hlookup_i). }
                rewrite list_lookup_insert; ii; clarify. } }
          { clear CIH2.
            intros Hmtid; split; first done.
            intros mtidn_t stidn_t Hmtidn_t.
            exists mtidn_t, stidn_t; split; first done.
            intros rtf rsf Hrsf Hrf.
            rewrite !list_insert_insert. ghcNormS; ghcNormT.
            eapply map_Forall_insert_union_with with (k := SchI.v_tid)
              in Hst1 as Hsts; revert Hsts.
            repeat match goal with
            | Hvalid : map_Forall _ ?a
                |- context [base.insert ?k1 (Some ?v1) ?a] =>
                state_insert_simpl k1 v1 Hvalid
            end.
            intros Hsts. pose proof Hsts as Hstt.
            zprogress. gbase. eapply (CIH rtf rsf); eauto.
            eexists (<[stid := (_, _, Some (ThreadOwner OwnerActive
              (rid, InProgress, (None, None))))]> tl),
              _, _, _, _, (<[rid:=InProgress]> reqmap); esplits; eauto.
            { rewrite list_fmap_insert //=. }
            { rewrite list_fmap_insert //=. }
            { eapply reqmap_rel_pend; eauto. }
            { intros i; destruct (decide (i = stid)); subst; cycle 1.
              { intros ??? Hlookup_i.
                rewrite list_lookup_insert_ne //= in Hlookup_i.
                pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
                split; first exact Hrel_i.
                exact (thread_role_wf_switch
                  stid stidn_t ths i no n Hwf_i). }
              rewrite list_lookup_insert; ii; clarify. split.
              { eapply (help_rel_job_loop j1 N); eauto.
                { etrans; last apply helpee_inprogress_resume_s_eq.
                  rewrite /owner_helping_job_itr /owner_helping_job_k
                    /helpee_inprogress_resume_s.
                  rewrite ?SRed.bind ?SBRed.bind ?bind_bind.
                  rewrite ?SBRed.ret ?bind_ret_l.
                  rewrite ?SRed.bind ?SBRed.bind ?bind_bind.
                  rewrite option_Assume_sred.
                  reflexivity. }
                { rewrite /helpee_inprogress_t. f_equal.
                  repeat (etrans; first hnorm_itr; symmetry;
                    etrans; first hnorm_itr; grind). } }
              done. }
            { exact (conj Hrsf Hrf). } }
        * eapply gsim_Choose_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros [ret0|]; rewrite list_insert_insert; ghcNormT.
          { eapply gsim_Guarantee_tgt;
              [lookup_tac; s; do 2 f_equal; hnorm_itr|].
            intros rt2 [Hrt2 Hupd].
            pose proof (res_rel_observe reqmap rt rs rid ret0 rt2
              (conj Hrs Hr) Hupd) as [Hdone _].
            eapply reqmap_rel_Some in Hreqmap as Hip; eauto.
            congruence. }
          eapply gsim_Choose_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros N2; rewrite list_insert_insert; ghcNormT.
          eapply gsim_Choose_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros arg2; rewrite list_insert_insert; ghcNormT.
          eapply gsim_Guarantee_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros rt2 [Hrt2 Hupd].
          pose proof (res_rel_claim reqmap rt rs rid N2 arg2 rt2
            (conj Hrs Hr) Hupd) as [Hpend _].
          eapply reqmap_rel_Some in Hreqmap as Hip; eauto.
          congruence.
        * eapply gsim_Choose_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros [ret0|]; rewrite list_insert_insert; ghcNormT.
          { eapply gsim_Guarantee_tgt;
              [lookup_tac; s; do 2 f_equal; hnorm_itr|].
            intros rt2 [Hrt2 Hupd].
            pose proof (res_rel_observe reqmap rt rs rid ret0 rt2
              (conj Hrs Hr) Hupd) as [Hdone Hres2].
            assert (Hdone0 : reqmap !! rid = Some (Done ret)).
            { eapply reqmap_rel_Some; eauto. }
            rewrite Hdone0 in Hdone. inv Hdone.
            rewrite list_insert_insert. ghcNormT.

            rewrite {1}yield_namespace_unfold.
            eapply gsim_tau_src;
              [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
            rewrite list_insert_insert.
            eapply gsim_Choose_src;
              [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
            exists None. rewrite list_insert_insert. ghcNormS.

            zprogress. gbase. eapply (CIH rt2 rs); eauto.
            eexists (<[stid := (_, _, None)]> tl), _, _, _, _, reqmap;
              esplits; eauto.
            { rewrite list_fmap_insert //=. }
            { rewrite list_fmap_insert //=. }
            { eapply reqmap_rel_done; eauto. }
            { intros i; destruct (decide (i = stid)); subst; cycle 1.
              { intros ??? Hlookup_i.
                rewrite list_lookup_insert_ne //= in Hlookup_i.
                exact (Hlookup _ _ _ _ Hlookup_i). }
              rewrite list_lookup_insert; ii; clarify. } }
          eapply gsim_Choose_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros N2; rewrite list_insert_insert; ghcNormT.
          eapply gsim_Choose_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros arg2; rewrite list_insert_insert; ghcNormT.
          eapply gsim_Guarantee_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros rt2 [Hrt2 Hupd].
          pose proof (res_rel_claim reqmap rt rs rid N2 arg2 rt2
            (conj Hrs Hr) Hupd) as [Hpend _].
          assert (Hdone0 : reqmap !! rid = Some (Done ret)).
          { eapply reqmap_rel_Some; eauto. }
          congruence.
    - intros Hmtid; split; first done.
        intros mtidn_t stidn_t Hmtidn_t.
        exists mtidn_t, stidn_t; split; first done.
        intros rtf rsf Hrsf Hrf.
        rewrite !list_insert_insert. ghcNormS; ghcNormT.
        eapply map_Forall_insert_union_with with (k := SchI.v_tid)
          in Hst1 as Hsts; revert Hsts.
        repeat match goal with
        | Hvalid : map_Forall _ ?a
            |- context [base.insert ?k1 (Some ?v1) ?a] =>
            state_insert_simpl k1 v1 Hvalid
        end.
        intros Hsts. pose proof Hsts as Hstt.
        zprogress. gbase. eapply (CIH rtf rsf); eauto.
        eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelpResume
          (rid, st, (owner_incoming, None))))]> tl),
          _, _, _, _, reqmap; esplits; eauto.
        { rewrite list_fmap_insert //=. }
        { rewrite list_fmap_insert //=. }
        { eapply reqmap_rel_owner_phase; eauto. }
        { intros i; destruct (decide (i = stid)); subst; cycle 1.
          { intros ??? Hlookup_i.
            rewrite list_lookup_insert_ne //= in Hlookup_i.
            pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
            split; first exact Hrel_i.
            exact (thread_role_wf_switch
              stid stidn_t ths i no n Hwf_i). }
          rewrite list_lookup_insert; ii; clarify. split.
          { destruct Htail.
            - eapply help_rel_owner_prehelp_resume; eauto.
              { etrans; last apply helpee_inprogress_resume_s_eq.
                rewrite /owner_helping_job_itr /owner_helping_job_k
                  /helpee_inprogress_resume_s.
                rewrite ?SRed.bind ?SBRed.bind ?bind_bind.
                rewrite ?SBRed.ret ?bind_ret_l.
                rewrite ?SRed.bind ?SBRed.bind ?bind_bind.
                rewrite option_Assume_sred.
                reflexivity. }
              { rewrite /owner_prehelp_resume_t. f_equal.
                fold (HelpingOn.prehelp_step mn N).
                change (HelpingOn.prehelp mn N) with
                  (ITree.iter (HelpingOn.prehelp_step mn N) ()).
                rewrite !SRed.bind !SBRed.bind ?SRed.ret ?SBRed.ret
                  ?bind_ret_l !bind_bind.
                reflexivity. }
            - eapply help_rel_owner_prehelp_resume_inprogress; eauto.
              { etrans; last apply helpee_inprogress_resume_s_eq.
                rewrite /owner_helping_job_itr /owner_helping_job_k
                  /helpee_inprogress_resume_s.
                rewrite ?SRed.bind ?SBRed.bind ?bind_bind.
                rewrite ?SBRed.ret ?bind_ret_l.
                rewrite ?SRed.bind ?SBRed.bind ?bind_bind.
                rewrite option_Assume_sred.
                reflexivity. }
              { rewrite /owner_prehelp_resume_t. f_equal.
                fold (HelpingOn.prehelp_step mn N).
                change (HelpingOn.prehelp mn N) with
                  (ITree.iter (HelpingOn.prehelp_step mn N) ()).
                rewrite !SRed.bind !SBRed.bind ?SRed.ret ?SBRed.ret
                  ?bind_ret_l !bind_bind.
                reflexivity. }
            - eapply help_rel_owner_prehelp_resume_done; eauto.
              { rewrite /helpee_done_s.
                rewrite SRed.bind option_Assume_sred SRed.ret.
                rewrite !SBRed.bind !bind_bind.
                reflexivity. }
              { rewrite /owner_prehelp_resume_t. f_equal.
                fold (HelpingOn.prehelp_step mn N).
                change (HelpingOn.prehelp mn N) with
                  (ITree.iter (HelpingOn.prehelp_step mn N) ()).
                rewrite !SRed.bind !SBRed.bind ?SRed.ret ?SBRed.ret
                  ?bind_ret_l !bind_bind.
                reflexivity. } }
          { destruct Htail; simpl; last done.
            all: apply list_lookup_fmap_Some in Hmtid
              as [[? ?] [? ?]]; clarify.
            all: rewrite /thread_role_wf /=; esplits; eauto. } }
        { exact (conj Hrsf Hrf). }
  }
  1: {
    pose proof H7 as Howner.
    eapply owner_helping_view_unfold in Howner as
      [A_owner [itr_owner [k_owner [Hsource [Howned Htail]]]]].
    rewrite Hsource in Htid.
    eapply lookup_lt_Some in Htid as Htidlen.
    eapply gsim_tau_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    eapply gsim_tau_tgt;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].

    pose proof Hreqmap as Hreqmap'.
    destruct Hreqmap' as
      [Hnodup [[f [Hf1 [Hf2 Hf3]]] [Hrel1 Hrel2]]].
    destruct (Hf2 stid) as [_ Hhelper].
    assert (Hhelper_some : is_Some (helper_at tl stid)).
    { rewrite /helper_at list_lookup_fmap Htid; ss; eauto. }
    specialize (Hhelper Hhelper_some).
    destruct Hhelper as [stid_helpee Hfstid_helpee].
    assert (Hhelper_eq : helper_at tl stid =
      Some (help_rid, (help_arg, help_N))).
    { rewrite /helper_at list_lookup_fmap Htid //. }
    destruct (Hf3 stid stid_helpee help_rid (help_arg, help_N)
      Hfstid_helpee Hhelper_eq) as [outgoing Hhelpee_owner].
    destruct (owner_at_Some_inv _ _ _ Hhelpee_owner) as
      [[itr_helpee_s itr_helpee_t]
        [phase_helpee Hhelpee]].
    pose proof (Hlookup _ _ _ _ Hhelpee) as
      [Hhelpee_rel Hhelpee_wf].
    assert (Hneq : stid_helpee ≠ stid).
    { intros ->. rewrite Htid in Hhelpee. congruence. }
    pose proof (help_rel_helpee_incoming_steps phase_helpee help_N
      help_rid help_arg outgoing itr_helpee_s itr_helpee_t
      Hhelpee_rel) as Hincoming.
    destruct Hincoming as
      [outgoing0 phase_next k_helpee Hphase_next
        Hhelpee_source Hclaim_rel Hdone_rel
      |k_helpee Hhelpee_source|].
    2: simpl in Hhelpee_wf; destruct Hhelpee_wf as [Heq _];
      exfalso; apply Hneq; exact Heq.
    2: simpl in Hhelpee_wf; destruct Hhelpee_wf as [Heq _];
      exfalso; apply Hneq; exact Heq.
    subst itr_helpee_s.
    assert (Hhelpee_scheduled :
      ∃ mtid_helpee ro_helpee,
        ths !! mtid_helpee = Some (stid_helpee, ro_helpee)).
    { destruct phase_next; simpl in Hhelpee_wf.
      - exact Hhelpee_wf.
      - destruct Hhelpee_wf as [-> _]. contradiction.
      - exact Hhelpee_wf. }
    destruct Hhelpee_scheduled as
      [mtid_helpee [ro_helpee Hths_helpee]].
    eapply lookup_lt_Some in Hhelpee as Hhelpee_len.

    eapply gsim_option_Assume_Guarantee_src;
      [lookup_tac; do 2 f_equal|].
    { rewrite !SRed.bind !SBRed.bind !bind_bind.
      rewrite option_Assume_sred.
      rewrite ?SRed.ret ?SBRed.ret ?bind_ret_l.
      reflexivity. }

    eapply gsim_Call_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr
      |rewrite list_insert_insert].
    rewrite prog_s_yield; auto using wf_src.
    rewrite /yield /SchI.yield /cfunU /fbody_trivial; ired.
    rewrite -interpV_bind.
    eapply gsim_tau_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr
      |rewrite list_insert_insert].
    ghcNormS.

    eapply gsim_SGet_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|exact Hst1|]; s.
    rewrite list_insert_insert.
    match goal with
    | |- context[?st0 !! ?key] => state_lookup_simpl st0 key Hst1
    end.
    eapply gsim_tau_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    rewrite list_insert_insert.
    eapply gsim_GetTid_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
    rewrite list_insert_insert.

    eapply gsim_SGet_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|exact Hst1|]; s.
    rewrite list_insert_insert.
    match goal with
    | |- context[?st0 !! ?key] => state_lookup_simpl st0 key Hst1
    end.
    ghcNormS.
    destruct (ths !! mtid) as [[stid_cur ro_cur]|] eqn : Hmtid;
      ss; cycle 1.
    { rewrite Hmtid. ghcNormS.
      eapply gsim_Take_src;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss. }
    rewrite Hmtid. ghcNormS.
    destruct (decide (stid_cur = stid)) as [Heqstid|Hneqstid];
      [subst stid_cur|]; cycle 1.
    { ghcNormS.
      eapply gsim_Take_src;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss. }
    ghcNormS.
    rewrite /choose_index. ghcNormS.
    eapply gsim_Choose_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    unshelve eexists.
    { exists (mtid_helpee, stid_helpee).
      rewrite /= list_lookup_fmap Hths_helpee //. }
    rewrite list_insert_insert. ghcNormS.

    eapply gsim_SPut_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|exact Hst1|]; s.
    rewrite list_insert_insert. ghcNormS.
    eapply (map_Forall_insert_union_with _ _ SchI.v_tid)
      in Hst1 as Hsts; revert Hsts.
    repeat match goal with
    | Hvalid : map_Forall _ ?a
        |- context [base.insert ?k1 (Some ?v1) ?a] =>
        state_insert_simpl k1 v1 Hvalid
    end.
    intros Hsts.
    eapply gsim_tau_src; auto;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
    rewrite list_insert_insert. ghcNormS.
    eapply gsim_Yield_src; auto;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
    rewrite list_insert_insert. ghcNormS.

    eapply gsim_tau_src; auto.
    { rewrite !list_lookup_insert_ne //=.
      rewrite list_lookup_fmap Hhelpee //=. }

    ghcNormT. ghcNormS.
    eapply gsim_option_Assume_both_view;
      [lookup_tac; do 2 f_equal
      |lookup_tac; do 2 f_equal
      |exact Hrs|exact Hr|].
    intros rt1 rs1 Hrs1 Hr1.
    rewrite !list_insert_insert. ghcNormT. ghcNormS.

    generalize help_arg.
    revert Hrs1 Hr1; generalize rt1 rs1; gcofix CIH2.
    clear dependent rt1 rs1.
    intros rt1 rs1 Hrs1 Hr1 help_arg2.
    eapply (gsim_Yield_tgt
      (HelpAuth reqmap ∗ HelpRun reqmap) help_N);
      [by apply wf_src|exact WF|exact Hsts|exact Hst2
      |exact Hrs1|exact Hr1
      |by lookup_tac; s; do 2 f_equal; hnorm_itr
      |by lookup_tac; s; do 2 f_equal; hnorm_itr
      | |]; cycle 1.
    { (* freeze during foreign job execution *)
      clear CIH2.
      intros Hmtid_owner; split.
      { rewrite list_lookup_fmap Hmtid //=. }
      intros mtidn_t stidn_t Hmtidn_t.
      exists mtidn_t, stidn_t; split; first exact Hmtidn_t.
      intros rt2 rs2 Hrs2 Hr2.
      rewrite !list_insert_insert.
      assert (Hstn : map_Forall (const is_Some)
        ({[SchI.v_ths # ths↑; SchI.v_tid # mtidn_t↑]} +# st_ctx)).
      { eapply (map_Forall_insert_union_with _ _ SchI.v_tid)
          in Hsts as temp; revert temp.
        repeat match goal with
        | Hvalid : map_Forall _ ?a
            |- context [base.insert ?k1 (Some ?v1) ?a] =>
            state_insert_simpl k1 v1 Hvalid
        end.
        intros; eauto. }
      zprogress. gbase. eapply (CIH rt2 rs2); eauto.
      eexists
        (<[stid_helpee := (_, itr_helpee_t,
          Some (ThreadOwner phase_next
            (help_rid, InProgress,
              (Some (help_rid, help_arg2, help_N), outgoing0))))]>
          (<[stid := (_, _, Some (ThreadOwner OwnerPrehelpResume
            (rid, st,
              (owner_incoming,
                Some (help_rid, help_arg2, help_N)))))]> tl)),
        mtidn_t, stidn_t, ths, st_ctx, reqmap.
      esplits; try reflexivity.
      { rewrite !list_fmap_insert //=. }
      { rewrite !list_fmap_insert //=; f_equal.
        rewrite list_insert_commute //; f_equal.
        rewrite list_insert_id // list_lookup_fmap Hhelpee //=. }
      { rewrite list_insert_commute //.
        eapply (reqmap_rel_owner_id_2
          tl reqmap stid stid_helpee rid st
          help_rid (help_arg, help_N) (help_arg2, help_N)
          _ _ _ _ OwnerPrehelpResume phase_next
          owner_incoming outgoing0); eauto. }
      { rewrite list_insert_commute //.
        intros i; destruct (decide (i = stid)); subst; cycle 1.
        { intros ??? Hin. rewrite list_lookup_insert_ne //= in Hin.
          destruct (decide (i = stid_helpee)); subst.
          { rewrite list_lookup_insert in Hin; clarify. split.
            { eapply Hclaim_rel.
              rewrite /helpee_inprogress_s. f_equal.
              repeat (etrans; first hnorm_itr; symmetry;
                etrans; first hnorm_itr; grind). }
            destruct phase_next; simpl.
            - eauto.
            - contradiction.
            - eauto. }
          rewrite list_lookup_insert_ne // in Hin.
          pose proof (Hlookup _ _ _ _ Hin) as [Hrel_i Hwf_i].
          split; first exact Hrel_i.
          exact (thread_role_wf_switch
            stid stidn_t ths i no n Hwf_i). }
        intros ??? Hin.
        rewrite list_lookup_insert ?length_insert //= in Hin.
        clarify. split.
        { match goal with
          | |- help_rel ?owner_src _ _ =>
              replace owner_src with
                (⇓cris (tau;;
                  x <- ⇓sb(msk_scp (HelpingOn.scopes mn) msk_true) (
                    option_Assume owner_N;;;
                    ⇓smod(∅) (𝒴@{owner_N};;; itr_owner));;
                  k_owner x))
          end.
          { eapply (help_rel_owner_foreign_helper_inprogress
              rid st owner_incoming owner_N owner_ktr
              help_rid help_arg2 help_N); eauto.
            rewrite /helper_inprogress_t. f_equal.
            repeat (etrans; first hnorm_itr; symmetry;
              etrans; first hnorm_itr; grind). }
          rewrite !SRed.bind !SBRed.bind !bind_bind.
          rewrite ?SRed.ret ?SBRed.ret ?bind_ret_l.
          reflexivity. }
        rewrite /thread_role_wf /=.
        destruct st; simpl.
        - exists mtid, ro_cur. exact Hmtid.
        - destruct owner_incoming; simpl; last done.
          exists mtid, ro_cur. exact Hmtid.
        - done. }
      { exact Hstn. }
      { exact Hstn. }
      { exact (conj Hrs2 Hr2). }
    }

    (* execute the foreign job *)
    rewrite !list_insert_insert.
    rewrite {1}yield_namespace_unfold.
    eapply gsim_tau_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    rewrite list_insert_insert.
    eapply gsim_Choose_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    exists None. rewrite list_insert_insert. ghcNormS. ghcNormT.

    zprogress with smj_bot smj_bot _ _.
    eapply gsim_jobs_both_view;
      try by rewrite ?length_insert ?length_fmap.
    intros rt2 rs2 [help_arg3|ret1] Hrs2 Hr2.
    { (* repeat *)
      eapply gsim_tau_src;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      eapply gsim_tau_tgt;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      rewrite !list_insert_insert.
      rewrite {1 2}unfold_iter. ghcNormS. ghcNormT.
      greplace_s; cycle 1.
      { greplace_t; cycle 1.
        { gbase. eapply (CIH2 rt2 rs2 Hrs2 Hr2 help_arg3); eauto. }
        repeat f_equal; grind. }
      repeat f_equal; grind. }

    clear CIH2. ghcNormS. ghcNormT.
    rewrite {1}yield_namespace_unfold.
    eapply gsim_tau_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    rewrite list_insert_insert. ghcNormS.
    eapply gsim_Choose_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    exists (Some true). ghcNormS.
    rewrite list_insert_insert option_Guarantee_sred.

    eapply gsim_option_Guarantee_both_view;
      [lookup_tac; s; do 2 f_equal
      |lookup_tac; s; do 2 f_equal
      |exact Hrs2|exact Hr2|].
    intros rt3 rs3 Hrs3 Hr3.
    simpl. rewrite ?list_insert_insert.
    ghcNormS. rewrite lookup_empty.
    eapply gsim_tau_src; auto;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
    rewrite list_insert_insert.

    eapply gsim_Call_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr
      |rewrite list_insert_insert].
    rewrite prog_s_yield; auto using wf_src.
    rewrite /yield /SchI.yield /cfunU /fbody_trivial.
    rewrite /= bind_ret_l -interpV_bind.
    eapply gsim_tau_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr
      |rewrite list_insert_insert].
    ghcNormS.
    eapply gsim_SGet_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|exact Hsts|]; s.
    rewrite !list_insert_insert.
    match goal with
    | |- context[?st0 !! ?key] => state_lookup_simpl st0 key Hsts
    end.
    eapply gsim_tau_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    rewrite list_insert_insert.
    eapply gsim_GetTid_src.
    { rewrite list_lookup_insert ?length_insert ?length_fmap //=.
      do 2 f_equal.
      rewrite SBRed.bind SBRed.vis bind_bind.
      des_ifs.
      all: rewrite vis_trigger.
      all: try rewrite !SBRed.ret.
      all: try rewrite !bind_ret_l.
      all: try rewrite !bind_bind.
      all: reflexivity. }

    remember (fun x_ : Any.t =>
      tau;;
      ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true) (
        r0 <- Ret x_;;
        ⇓smod(∅) (Ret r0;;; option_Assume help_N;;; 𝒴@{help_N}));;;
      ret <- ⇓sb(msk_scp (HelpingOff.scopes mn) msk_true)
        (⇓smod(∅) (Ret ret1));;
      k_helpee (ret↑)) as helpee_tail eqn:Hhelpee_tail.
    eapply gsim_SGet_src.
    { rewrite list_lookup_insert.
      s.
      do 2 f_equal.
      rewrite SBRed.ret bind_ret_l.
      rewrite SRed.bind.
      try rewrite SRed.ret.
      try rewrite bind_ret_r.
      try rewrite bind_ret_l.
      hnorm_itr.
      rewrite !length_insert length_fmap.
      exact Hhelpee_len. }
    { exact Hsts. }
    s.
    subst helpee_tail.
    rewrite list_insert_insert.
    match goal with
    | |- context[?st0 !! ?key] => state_lookup_simpl st0 key Hsts
    end.
    ghcNormS.
    rewrite Hths_helpee; des_ifs_safe; ss. ghcNormS.
    rewrite decide_True //. ghcNormS.
    rewrite /choose_index.
    eapply gsim_Choose_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    unshelve eexists.
    { exists (mtid, stid).
      rewrite list_lookup_fmap Hmtid //=. }
    rewrite list_insert_insert.

    eapply gsim_SPut_src; auto;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
    rewrite list_insert_insert. ghcNormS.
    eapply (map_Forall_insert_union_with _ _ SchI.v_tid)
      in Hsts as Hsts2; revert Hsts2.
    repeat match goal with
    | Hvalid : map_Forall _ ?a
        |- context [base.insert ?k1 (Some ?v1) ?a] =>
        state_insert_simpl k1 v1 Hvalid
    end.
    intros Hsts2.
    eapply gsim_tau_src; auto;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
    rewrite list_insert_insert.
    eapply gsim_Yield_src; auto;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
    rewrite list_insert_insert. ghcNormS.
    rewrite list_insert_insert.
    rewrite list_insert_commute //.

    eapply gsim_tau_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
    ghcNormS. ghcNormT. rewrite !option_Assume_sred.
    eapply gsim_option_Assume_both_view;
      [lookup_tac; do 2 f_equal
      |lookup_tac; do 2 f_equal
      |exact Hrs3|exact Hr3|].
    rewrite !list_insert_insert. intros rt4 rs4 Hrs4 Hr4.

    assert (Hip : reqmap !! help_rid = Some InProgress).
    { eapply (Hrel1 stid_helpee); exact Hhelpee_owner. }
    pose proof (res_rel_publish reqmap rt4 rs4 help_rid ret1 Hip
      (conj Hrs4 Hr4)) as [rt5 [Hrt5 [Hdone5 Hres5]]].
    eapply gsim_Assume_tgt;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    exists rt5; splits; [exact Hrt5|exact Hdone5|].
    rewrite list_insert_insert. ghcNormT.

    zprogress. gbase. eapply (CIH rt5 rs4); eauto.
    set (i_helpee := ⇓cris (tau;; _)).
    eexists (<[stid := (_, ⇓cris (ktr_t () ↑),
      Some (ThreadOwner OwnerPrehelp
        (rid, st, (owner_incoming, None))))]>
      (<[stid_helpee := (i_helpee, itr_helpee_t,
        Some (ThreadOwner phase_next
          (help_rid, Done ret1, (None, outgoing0))))]> tl)),
      mtid, stid, ths, st_ctx, (<[help_rid:=Done ret1]> reqmap).
    esplits;
      try match goal with
      | |- context[map_Forall _] => fail
      | |- _ => eauto
      end.
    { rewrite ?list_fmap_insert //=. }
    { rewrite ?list_fmap_insert //=.
      do 2 f_equal. rewrite list_insert_id //.
      rewrite list_lookup_fmap Hhelpee //=. }
    { eapply (reqmap_rel_owner_inprogress_done
        tl reqmap stid stid_helpee rid st
        help_rid (help_arg, help_N) ret1
        _ _ _ _ OwnerPrehelpResume OwnerPrehelp phase_next
        owner_incoming outgoing0); eauto. }
    { intros i; destruct (decide (i = stid)); subst.
      { intros ??? Hin.
        rewrite list_lookup_insert ?length_insert in Hin; ss; clarify.
        split; last done.
        rewrite interp_sandbox_yield_namespace_bind.
        rewrite <- interpV_tau.
        eapply H9. exact H7. }
      destruct (decide (i = stid_helpee)); subst.
      { intros ??? Hin.
        rewrite list_lookup_insert_ne // list_lookup_insert // in Hin.
        clarify. split.
        { eapply Hdone_rel. subst i_helpee.
          rewrite /helpee_done_s. f_equal. grind.
          repeat (etrans; first hnorm_itr; symmetry;
            etrans; first hnorm_itr; grind). }
        eapply thread_role_wf_owner_done_nonprehelp.
        exact Hphase_next. }
      intros ??? Hin. rewrite ?list_lookup_insert_ne // in Hin.
      eapply Hlookup; eauto. }
  }
  1: {
    eapply lookup_lt_Some in Htid as Htidlen.
    eapply gsim_tau_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    eapply gsim_tau_tgt;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    eapply gsim_option_Assume_both_view;
      [lookup_tac; do 2 f_equal; hnorm_itr
      |lookup_tac; do 2 f_equal; hnorm_itr
      |exact Hrs|exact Hr|].
    intros rt1 rs1 Hrs1 Hr1.
    rewrite !list_insert_insert. ghcNormS. ghcNormT.
    eapply (gsim_Yield_tgt
      (HelpAuth reqmap ∗ HelpRun reqmap) N);
      [by apply wf_src|exact WF|exact Hst1|exact Hst2
      |exact Hrs1|exact Hr1
      |by lookup_tac; s; do 2 f_equal; hnorm_itr
      |by lookup_tac; s; do 2 f_equal; hnorm_itr
      | |].
    - rewrite !list_insert_insert. ghcNormS. ghcNormT.
      eapply gsim_Choose_tgt;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|].
	      intros again. destruct again.
	      + rewrite list_insert_insert. ghcNormT.
	      eapply gsim_Choose_tgt;
	        [lookup_tac; s; do 2 f_equal; hnorm_itr|].
	      intros selected. destruct selected.
	      * (* selected request *)
	      rewrite list_insert_insert. ghcNormT.
	      zprogress. gbase. eapply (CIH rt1 rs1); eauto.
      eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelp
        (rid, Pend N arg, (None, None))))]> tl),
        _, _, _, _, reqmap; ss; esplits; eauto.
      { rewrite list_fmap_insert //=. }
      { rewrite list_fmap_insert //=. }
      { eapply reqmap_rel_owner_phase; eauto. }
      { intros i; destruct (decide (i = stid)); subst; cycle 1.
        { intros ??? Hlookup_i.
          rewrite list_lookup_insert_ne //= in Hlookup_i.
          exact (Hlookup _ _ _ _ Hlookup_i). }
        rewrite list_lookup_insert; ii; clarify. split.
        { eapply help_rel_owner_prehelp_help_owned
            with (itr_s_before := helpee_inprogress_s N arg k_s)
              (itr_s_owned := helpee_inprogress_owned_s N arg k_s).
          { apply owner_helping_pend. }
          { rewrite /helpee_inprogress_owned_s
              yield_namespace_unfold /yield_namespace_step.
            rewrite !SRed.bind !SBRed.bind !interpV_bind !bind_bind.
            apply bind_extk. intros u. destruct u.
            apply bind_extk. intros lr. destruct lr as [arg1|ret].
            all: rewrite !SRed.bind !SBRed.bind !interpV_bind !bind_bind.
            all: apply bind_extk; intros r0.
            all: rewrite !SRed.bind !SBRed.bind !interpV_bind !bind_bind.
            all: rewrite !SRed.ret !SBRed.ret !interpV_ret !bind_ret_l.
            all: reflexivity. }
          { rewrite /owner_prehelp_help_t. f_equal.
            fold (HelpingOn.prehelp_step mn N).
            change (HelpingOn.prehelp mn N) with
              (ITree.iter (HelpingOn.prehelp_step mn N) ()).
            rewrite !SRed.bind !SBRed.bind ?SRed.ret ?SBRed.ret
              ?bind_ret_l !bind_bind.
            rewrite SRed.call SBRed.tau.
            change (SModTr.HoareCall
              (∅.1 !! funid (Helping.help mn)) None
              (Helping.help mn) N↑) with
              ((trigger (Call (Helping.help mn) N↑)) :
                itree crisE Any.t).
            rewrite bind_tau.
            f_equal. f_equal.
            etrans; first hnorm_itr.
            symmetry; etrans; first hnorm_itr.
            f_equal. extensionality r0.
            rewrite SBRed.ret bind_ret_l.
            etrans; first hnorm_itr.
            symmetry; etrans; first hnorm_itr.
            rewrite /HelpingOn.try_run.
            rewrite !SRed.bind !SBRed.bind ?SRed.ret ?SBRed.ret
              ?bind_ret_l !bind_bind.
            rewrite ?bind_ret_l.
            reflexivity. }
	          exact H8. }
	        done. }
	      { exact (conj Hrs1 Hr1). }
	      * (* no selected request *)
	        rewrite list_insert_insert.
	        zprogress. gbase. eapply (CIH rt1 rs1); eauto.
	        eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelp
	          (rid, Pend N arg, (None, None))))]> tl),
	          _, _, _, _, reqmap; ss; esplits; eauto.
	        { rewrite list_fmap_insert //=. }
	        { rewrite list_fmap_insert //=. }
	        { eapply reqmap_rel_owner_phase; eauto. }
	        { intros i; destruct (decide (i = stid)); subst; cycle 1.
	          { intros ??? Hlookup_i.
	            rewrite list_lookup_insert_ne //= in Hlookup_i.
	            exact (Hlookup _ _ _ _ Hlookup_i). }
	          rewrite list_lookup_insert; ii; clarify. split.
	          { match goal with
	            | |- help_rel ?itr_s _ _ =>
	                assert (Howned :
	                  helpee_inprogress_owned_s N arg k_s = itr_s) by
	                  (rewrite /helpee_inprogress_owned_s
	                    yield_namespace_unfold /yield_namespace_step;
	                    rewrite !SRed.bind !SBRed.bind !interpV_bind
	                      !bind_bind;
	                    apply bind_extk; intros u; destruct u;
	                    apply bind_extk; intros lr;
	                    destruct lr as [arg1|ret];
	                    rewrite !SRed.bind !SBRed.bind !interpV_bind
	                      !bind_bind;
	                    apply bind_extk; intros r0;
	                    rewrite !SRed.bind !SBRed.bind !interpV_bind
	                      !bind_bind;
	                    rewrite !SRed.ret !SBRed.ret !interpV_ret
	                      !bind_ret_l;
	                    reflexivity);
	                rewrite -Howned
	            end.
	            eapply help_rel_owner_prehelp_loop_owned
	              with (itr_s_before := helpee_inprogress_s N arg k_s).
	            { apply owner_helping_pend. }
	            { etrans; last apply owner_prehelp_loop_normal_t_eq.
	              rewrite /owner_prehelp_loop_normal_t
	                /HelpingOn.try_run.
	              fold (HelpingOn.prehelp_step mn N).
	              change (HelpingOn.prehelp mn N) with
	                (ITree.iter (HelpingOn.prehelp_step mn N) ()).
	              rewrite prehelp_step_unfold_fun.
	              rewrite ?interpV_bind ?SBRed.bind ?SRed.bind ?bind_bind.
	              rewrite ?interpV_ret ?SBRed.ret ?SRed.ret ?bind_ret_l.
	              rewrite ?interpV_tau ?SBRed.tau ?SRed.tau ?bind_tau.
	              rewrite ?SRed.bind ?SBRed.bind ?interpV_bind ?bind_bind.
	              rewrite ?SRed.ret ?SBRed.ret ?interpV_ret ?bind_ret_l.
	              rewrite !SBRed.tau !interpV_tau !bind_tau.
	              rewrite SRed.tau SBRed.tau interpV_tau bind_tau.
	              rewrite SRed.ret SBRed.ret interpV_ret bind_ret_l.
	              rewrite ?SBRed.ret ?interpV_ret ?bind_ret_l.
	              apply tau_ext.
	              rewrite interpV_bind.
	              rewrite SRed.tau SBRed.tau interpV_tau bind_tau.
	              apply tau_ext.
	              apply bind_extk. intros [].
	              rewrite interpV_bind.
	              apply bind_extk. intros oret.
	              reflexivity. }
	            exact H8. }
	          done. }
	        { exact (conj Hrs1 Hr1). }
	      + rewrite list_insert_insert. ghcNormT.
        rewrite /HelpingOn.try_run.

        eapply gsim_Choose_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros [ret0|]; rewrite list_insert_insert; ghcNormT.
        { eapply gsim_Guarantee_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros rt2 [Hrt2 Hupd].
          pose proof (res_rel_observe reqmap rt1 rs1 rid ret0 rt2
            (conj Hrs1 Hr1) Hupd) as [Hdone _].
          eapply reqmap_rel_Some in Hreqmap as Hpending; eauto.
          congruence. }
        eapply gsim_Choose_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros N2; rewrite list_insert_insert; ghcNormT.
        eapply gsim_Choose_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros arg2; rewrite list_insert_insert; ghcNormT.
        eapply gsim_Guarantee_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros rt2 [Hrt2 Hupd].
        pose proof (res_rel_claim reqmap rt1 rs1 rid N2 arg2 rt2
          (conj Hrs1 Hr1) Hupd) as [Hpend Hres2].
        eapply reqmap_rel_Some in Hreqmap as Hpending; eauto.
        rewrite Hpending in Hpend.
        injection Hpend as HN Harg. subst N2. subst arg2.
        rewrite list_insert_insert. ghcNormT.
        pose proof Hres2 as [Hrs2 Hr2].

        generalize arg at 1 2.
        revert Hrs2 Hr2; generalize rt2 rs1.
        gcofix CIH2.
        clear dependent rt2.
        intros rt2 rs2 Hrs2 Hr2 j1. zprogress.
        rewrite unfold_iter.
        eapply gsim_Yield_tgt; eauto using wf_src;
          (try by lookup_tac; s; do 2 f_equal; hnorm_itr).
        { rewrite !list_insert_insert. ghcNormT.
          rewrite {1}yield_namespace_unfold.
          eapply gsim_tau_src;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          rewrite list_insert_insert.
          eapply gsim_Choose_src;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          exists None. rewrite list_insert_insert. ghcNormS.
          zprogress with smj_bot smj_bot _ _.
          eapply gsim_jobs_both_view; rewrite ?length_fmap //.
          intros rt3 rs3 [j2|ret1] Hrs3 Hr3.
          { eapply gsim_tau_src;
              [lookup_tac; s; do 2 f_equal; hnorm_itr|].
            eapply gsim_tau_tgt;
              [lookup_tac; s; do 2 f_equal; hnorm_itr|].
            rewrite !list_insert_insert.
            rewrite {1}unfold_iter. ghcNormS.
            greplace_s; cycle 1.
            { gbase. eapply (CIH2 rt3 rs3 Hrs3 Hr3 j2); eauto. }
            repeat f_equal.
            symmetry. rewrite bind_bind. reflexivity. }

          clear CIH2.
          rewrite {1}yield_namespace_unfold.
          eapply gsim_tau_src;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          rewrite list_insert_insert.
          eapply gsim_Choose_src;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          exists None. rewrite list_insert_insert. ghcNormS.

          ghcNormT.
          assert (Hip : (<[rid:=InProgress]> reqmap) !! rid =
            Some InProgress) by apply lookup_insert.
          pose proof (res_rel_publish (<[rid:=InProgress]> reqmap)
            rt3 rs3 rid ret1 Hip (conj Hrs3 Hr3)) as
            [rt4 [Hrt4 [Hupd4 Hres4]]].
          rewrite insert_insert in Hres4.
          eapply gsim_Assume_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          exists rt4; splits; [exact Hrt4|exact Hupd4|].
          rewrite list_insert_insert. ghcNormT.

          gbase. eapply (CIH rt4 rs3); eauto.
          eexists (<[stid := (_, _, None)]> tl), _, _, _, _,
            (<[rid:=Done ret1]> reqmap); ss; esplits; eauto.
          { rewrite list_fmap_insert //=. }
          { rewrite list_fmap_insert //=. }
          { eapply reqmap_rel_done_2; eauto. }
          { intros i; destruct (decide (i = stid)); subst; cycle 1.
            { intros ??? Hlookup_i.
              rewrite list_lookup_insert_ne //= in Hlookup_i.
              exact (Hlookup _ _ _ _ Hlookup_i). }
            rewrite list_lookup_insert; ii; clarify. }
        }

        intros Hmtid; split; first done.
        intros mtidn_t stidn_t Hmtidn_t.
        exists mtidn_t, stidn_t; split; first done.
        intros rtf rsf Hrsf Hrf.
        rewrite !list_insert_insert. ghcNormS; ghcNormT.
        eapply map_Forall_insert_union_with with (k := SchI.v_tid)
          in Hst1 as Hsts2; revert Hsts2.
        repeat match goal with
        | Hvalid : map_Forall _ ?a
            |- context [base.insert ?k1 (Some ?v1) ?a] =>
            state_insert_simpl k1 v1 Hvalid
        end.
        intros Hsts2. pose proof Hsts2 as Hstt4.
        zprogress. gbase. eapply (CIH rtf rsf); eauto.
        eexists (<[stid := (_, _, Some (ThreadOwner OwnerActive
          (rid, InProgress, (None, None))))]> tl),
          _, _, _, _, (<[rid:=InProgress]> reqmap); esplits; eauto.
        { rewrite list_fmap_insert //=. }
        { rewrite list_fmap_insert //=. }
        { eapply reqmap_rel_pend; eauto. }
        { intros i; destruct (decide (i = stid)); subst; cycle 1.
          { intros ??? Hlookup_i.
            rewrite list_lookup_insert_ne //= in Hlookup_i.
            pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
            split; first exact Hrel_i.
            exact (thread_role_wf_switch
              stid stidn_t ths i no n Hwf_i). }
          rewrite list_lookup_insert; ii; clarify. split.
          { eapply (help_rel_job_loop j1 N); eauto.
            { rewrite /helpee_inprogress_s. f_equal.
              repeat (etrans; first hnorm_itr; symmetry;
                etrans; first hnorm_itr; grind). }
            { rewrite /helpee_inprogress_t. f_equal.
              repeat (etrans; first hnorm_itr; symmetry;
                etrans; first hnorm_itr; grind). } }
          done. }
        { exact (conj Hrsf Hrf). }
    - intros Hmtid; split; first done.
      intros mtidn_t stidn_t Hmtidn_t.
      exists mtidn_t, stidn_t; split; first done.
      intros rtp rsp Hrsfreeze Hrfreeze.
      rewrite !list_insert_insert. ghcNormS; ghcNormT.
      eapply map_Forall_insert_union_with with (k := SchI.v_tid)
        in Hst1 as Hsts; revert Hsts.
      repeat match goal with
      | Hvalid : map_Forall _ ?a
          |- context [base.insert ?k1 (Some ?v1) ?a] =>
          state_insert_simpl k1 v1 Hvalid
      end.
      intros Hsts. pose proof Hsts as Hstt.
      zprogress. gbase. eapply (CIH rtp rsp); eauto.
      eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelpResume
        (rid, Pend N arg, (None, None))))]> tl),
        _, _, _, _, reqmap; esplits; eauto.
      { rewrite list_fmap_insert //=. }
      { rewrite list_fmap_insert //=. }
      { eapply reqmap_rel_id; eauto. }
      { intros i; destruct (decide (i = stid)); subst; cycle 1.
        { intros ??? Hlookup_i.
          rewrite list_lookup_insert_ne //= in Hlookup_i.
          pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
          split; first exact Hrel_i.
          exact (thread_role_wf_switch
            stid stidn_t ths i no n Hwf_i). }
        rewrite list_lookup_insert; ii; clarify. split.
        { eapply help_rel_owner_prehelp_resume; eauto.
          { rewrite /helpee_inprogress_s. f_equal.
            repeat (etrans; first hnorm_itr; symmetry;
              etrans; first hnorm_itr; grind). } }
        apply list_lookup_fmap_Some in Hmtid as [[? ?] [? ?]]; clarify. }
      { exact (conj Hrsfreeze Hrfreeze). }
  }
  1: {
    eapply lookup_lt_Some in Htid as Htidlen.
    eapply gsim_tau_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    eapply gsim_tau_tgt;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    eapply gsim_option_Assume_both_view;
      [lookup_tac; do 2 f_equal; hnorm_itr
      |lookup_tac; do 2 f_equal; hnorm_itr
      |exact Hrs|exact Hr|].
    intros rt1 rs1 Hrs1 Hr1.
    rewrite !list_insert_insert. ghcNormS. ghcNormT.
    eapply (gsim_Yield_tgt
      (HelpAuth reqmap ∗ HelpRun reqmap) N);
      [by apply wf_src|exact WF|exact Hst1|exact Hst2
      |exact Hrs1|exact Hr1
      |by lookup_tac; s; do 2 f_equal; hnorm_itr
      |by lookup_tac; s; do 2 f_equal; hnorm_itr
      | |].
    - rewrite !list_insert_insert. ghcNormS. ghcNormT.
      eapply gsim_Choose_tgt;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|].
	      intros again. destruct again.
	      + rewrite list_insert_insert. ghcNormT.
	      eapply gsim_Choose_tgt;
	        [lookup_tac; s; do 2 f_equal; hnorm_itr|].
	      intros selected. destruct selected.
	      * (* selected request *)
	      rewrite list_insert_insert. ghcNormT.
	      zprogress. gbase. eapply (CIH rt1 rs1); eauto.
      eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelp
        (rid, InProgress, (Some (rid, arg, N), None))))]> tl),
        _, _, _, _, reqmap; ss; esplits; eauto.
      { rewrite list_fmap_insert //=. }
      { rewrite list_fmap_insert //=. }
      { eapply reqmap_rel_owner_phase; eauto. }
      { intros i; destruct (decide (i = stid)); subst; cycle 1.
        { intros ??? Hlookup_i.
          rewrite list_lookup_insert_ne //= in Hlookup_i.
          exact (Hlookup _ _ _ _ Hlookup_i). }
        rewrite list_lookup_insert; ii; clarify. split.
        { eapply help_rel_owner_prehelp_help_owned
            with (itr_s_before := helpee_inprogress_s N arg k_s)
              (itr_s_owned := helpee_inprogress_owned_s N arg k_s).
          { apply owner_helping_inprogress. }
          { rewrite /helpee_inprogress_owned_s
              yield_namespace_unfold /yield_namespace_step.
            rewrite !SRed.bind !SBRed.bind !interpV_bind !bind_bind.
            apply bind_extk. intros u. destruct u.
            apply bind_extk. intros lr. destruct lr as [arg1|ret].
            all: rewrite !SRed.bind !SBRed.bind !interpV_bind !bind_bind.
            all: apply bind_extk; intros r0.
            all: rewrite !SRed.bind !SBRed.bind !interpV_bind !bind_bind.
            all: rewrite !SRed.ret !SBRed.ret !interpV_ret !bind_ret_l.
            all: reflexivity. }
          { rewrite /owner_prehelp_help_t. f_equal.
            fold (HelpingOn.prehelp_step mn N).
            change (HelpingOn.prehelp mn N) with
              (ITree.iter (HelpingOn.prehelp_step mn N) ()).
            rewrite !SRed.bind !SBRed.bind ?SRed.ret ?SBRed.ret
              ?bind_ret_l !bind_bind.
            rewrite SRed.call SBRed.tau.
            change (SModTr.HoareCall
              (∅.1 !! funid (Helping.help mn)) None
              (Helping.help mn) N↑) with
              ((trigger (Call (Helping.help mn) N↑)) :
                itree crisE Any.t).
            rewrite bind_tau.
            f_equal. f_equal.
            etrans; first hnorm_itr.
            symmetry; etrans; first hnorm_itr.
            f_equal. extensionality r0.
            rewrite SBRed.ret bind_ret_l.
            etrans; first hnorm_itr.
            symmetry; etrans; first hnorm_itr.
            rewrite /HelpingOn.try_run.
            rewrite !SRed.bind !SBRed.bind ?SRed.ret ?SBRed.ret
              ?bind_ret_l !bind_bind.
            rewrite ?bind_ret_l.
            reflexivity. }
	          exact H8. }
	        done. }
	      { exact (conj Hrs1 Hr1). }
	      * (* no selected request *)
	        rewrite list_insert_insert.
	        zprogress. gbase. eapply (CIH rt1 rs1); eauto.
	        eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelp
	          (rid, InProgress, (Some (rid, arg, N), None))))]> tl),
	          _, _, _, _, reqmap; ss; esplits; eauto.
	        { rewrite list_fmap_insert //=. }
	        { rewrite list_fmap_insert //=. }
	        { eapply reqmap_rel_owner_phase; eauto. }
	        { intros i; destruct (decide (i = stid)); subst; cycle 1.
	          { intros ??? Hlookup_i.
	            rewrite list_lookup_insert_ne //= in Hlookup_i.
	            exact (Hlookup _ _ _ _ Hlookup_i). }
	          rewrite list_lookup_insert; ii; clarify. split.
	          { match goal with
	            | |- help_rel ?itr_s _ _ =>
	                assert (Howned :
	                  helpee_inprogress_owned_s N arg k_s = itr_s) by
	                  (rewrite /helpee_inprogress_owned_s
	                    yield_namespace_unfold /yield_namespace_step;
	                    rewrite !SRed.bind !SBRed.bind !interpV_bind
	                      !bind_bind;
	                    apply bind_extk; intros u; destruct u;
	                    apply bind_extk; intros lr;
	                    destruct lr as [arg1|ret];
	                    rewrite !SRed.bind !SBRed.bind !interpV_bind
	                      !bind_bind;
	                    apply bind_extk; intros r0;
	                    rewrite !SRed.bind !SBRed.bind !interpV_bind
	                      !bind_bind;
	                    rewrite !SRed.ret !SBRed.ret !interpV_ret
	                      !bind_ret_l;
	                    reflexivity);
	                rewrite -Howned
	            end.
	            eapply help_rel_owner_prehelp_loop_owned
	              with (itr_s_before := helpee_inprogress_s N arg k_s).
	            { apply owner_helping_inprogress. }
	            { etrans; last apply owner_prehelp_loop_normal_t_eq.
	              rewrite /owner_prehelp_loop_normal_t
	                /HelpingOn.try_run.
	              fold (HelpingOn.prehelp_step mn N).
	              change (HelpingOn.prehelp mn N) with
	                (ITree.iter (HelpingOn.prehelp_step mn N) ()).
	              rewrite prehelp_step_unfold_fun.
	              rewrite ?interpV_bind ?SBRed.bind ?SRed.bind ?bind_bind.
	              rewrite ?interpV_ret ?SBRed.ret ?SRed.ret ?bind_ret_l.
	              rewrite ?interpV_tau ?SBRed.tau ?SRed.tau ?bind_tau.
	              rewrite ?SRed.bind ?SBRed.bind ?interpV_bind ?bind_bind.
	              rewrite ?SRed.ret ?SBRed.ret ?interpV_ret ?bind_ret_l.
	              rewrite !SBRed.tau !interpV_tau !bind_tau.
	              rewrite SRed.tau SBRed.tau interpV_tau bind_tau.
	              rewrite SRed.ret SBRed.ret interpV_ret bind_ret_l.
	              rewrite ?SBRed.ret ?interpV_ret ?bind_ret_l.
	              apply tau_ext.
	              rewrite interpV_bind.
	              rewrite SRed.tau SBRed.tau interpV_tau bind_tau.
	              apply tau_ext.
	              apply bind_extk. intros [].
	              rewrite interpV_bind.
	              apply bind_extk. intros oret.
	              reflexivity. }
	            exact H8. }
	          done. }
	        { exact (conj Hrs1 Hr1). }
	      + rewrite list_insert_insert. ghcNormT.
        rewrite /HelpingOn.try_run.
        eapply gsim_Choose_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros [ret0|]; rewrite list_insert_insert; ghcNormT.
        { eapply gsim_Guarantee_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros rt2 [Hrt2 Hupd].
          pose proof (res_rel_observe reqmap rt1 rs1 rid ret0 rt2
            (conj Hrs1 Hr1) Hupd) as [Hdone _].
          assert (Hip : reqmap !! rid = Some InProgress).
          { eapply reqmap_rel_Some; eauto. }
          congruence. }
        eapply gsim_Choose_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros N2; rewrite list_insert_insert; ghcNormT.
        eapply gsim_Choose_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros arg2; rewrite list_insert_insert; ghcNormT.
        eapply gsim_Guarantee_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros rt2 [Hrt2 Hupd].
        pose proof (res_rel_claim reqmap rt1 rs1 rid N2 arg2 rt2
          (conj Hrs1 Hr1) Hupd) as [Hpend _].
        assert (Hip : reqmap !! rid = Some InProgress).
        { eapply reqmap_rel_Some; eauto. }
        congruence.
    - intros Hmtid; split; first done.
      intros mtidn_t stidn_t Hmtidn_t.
      exists mtidn_t, stidn_t; split; first done.
      intros rtp rsp Hrsfreeze Hrfreeze.
      rewrite !list_insert_insert. ghcNormS; ghcNormT.
      eapply map_Forall_insert_union_with with (k := SchI.v_tid)
        in Hst1 as Hsts; revert Hsts.
      repeat match goal with
      | Hvalid : map_Forall _ ?a
          |- context [base.insert ?k1 (Some ?v1) ?a] =>
          state_insert_simpl k1 v1 Hvalid
      end.
      intros Hsts. pose proof Hsts as Hstt.
      zprogress. gbase. eapply (CIH rtp rsp); eauto.
      eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelpResume
        (rid, InProgress, (Some (rid, arg, N), None))))]> tl),
        _, _, _, _, reqmap; esplits; eauto.
      { rewrite list_fmap_insert //=. }
      { rewrite list_fmap_insert //=. }
      { eapply reqmap_rel_id; eauto. }
      { intros i; destruct (decide (i = stid)); subst; cycle 1.
        { intros ??? Hlookup_i.
          rewrite list_lookup_insert_ne //= in Hlookup_i.
          pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
          split; first exact Hrel_i.
          exact (thread_role_wf_switch
            stid stidn_t ths i no n Hwf_i). }
        rewrite list_lookup_insert; ii; clarify. split.
        { eapply help_rel_owner_prehelp_resume_inprogress; eauto.
          { rewrite /helpee_inprogress_s. f_equal.
            repeat (etrans; first hnorm_itr; symmetry;
              etrans; first hnorm_itr; grind). } }
        apply list_lookup_fmap_Some in Hmtid as [[? ?] [? ?]]; clarify. }
      { exact (conj Hrsfreeze Hrfreeze). }
  }
  1: {
    eapply lookup_lt_Some in Htid as Htidlen.
    eapply gsim_tau_src;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    eapply gsim_tau_tgt;
      [lookup_tac; s; do 2 f_equal; hnorm_itr|].
    ghcNormS. ghcNormT. rewrite option_Assume_sred.
    eapply gsim_option_Assume_both_view;
      [lookup_tac; do 2 f_equal
      |lookup_tac; do 2 f_equal
      |exact Hrs|exact Hr|].
    intros rt1 rs1 Hrs1 Hr1.
    rewrite !list_insert_insert. ghcNormS. ghcNormT.
    eapply (gsim_Yield_tgt
      (HelpAuth reqmap ∗ HelpRun reqmap) N);
      [by apply wf_src|exact WF|exact Hst1|exact Hst2
      |exact Hrs1|exact Hr1
      |by lookup_tac; s; do 2 f_equal; hnorm_itr
      |by lookup_tac; s; do 2 f_equal; hnorm_itr
      | |].
    - rewrite !list_insert_insert. ghcNormS. ghcNormT.
      eapply gsim_Choose_tgt;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|].
	      intros again. destruct again.
	      + rewrite list_insert_insert. ghcNormT.
	      eapply gsim_Choose_tgt;
	        [lookup_tac; s; do 2 f_equal; hnorm_itr|].
	      intros selected. destruct selected.
	      * (* selected request *)
	      rewrite list_insert_insert. ghcNormT.
	      zprogress. gbase. eapply (CIH rt1 rs1); eauto.
      eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelp
        (rid, Done ret, (None, None))))]> tl),
        _, _, _, _, reqmap; ss; esplits; eauto.
      { rewrite list_fmap_insert //=. }
      { rewrite list_fmap_insert //=. }
      { eapply reqmap_rel_owner_phase; eauto. }
      { intros i; destruct (decide (i = stid)); subst; cycle 1.
        { intros ??? Hlookup_i.
          rewrite list_lookup_insert_ne //= in Hlookup_i.
          exact (Hlookup _ _ _ _ Hlookup_i). }
        rewrite list_lookup_insert; ii; clarify. split; last done.
        eapply help_rel_owner_prehelp_help_owned
          with (itr_s_before := helpee_done_s N ret k_s)
            (itr_s_owned := helpee_done_owned_s N ret k_s).
        { apply owner_helping_done. }
        { apply helpee_done_owned_s_after_assume. }
        { rewrite /owner_prehelp_help_t. f_equal.
          fold (HelpingOn.prehelp_step mn N).
          change (HelpingOn.prehelp mn N) with
            (ITree.iter (HelpingOn.prehelp_step mn N) ()).
          rewrite !SRed.bind !SBRed.bind ?SRed.ret ?SBRed.ret
            ?bind_ret_l !bind_bind.
          rewrite SRed.call SBRed.tau.
          change (SModTr.HoareCall
            (∅.1 !! funid (Helping.help mn)) None
            (Helping.help mn) N↑) with
            ((trigger (Call (Helping.help mn) N↑)) :
              itree crisE Any.t).
          rewrite bind_tau.
          f_equal. f_equal.
          etrans; first hnorm_itr.
          symmetry; etrans; first hnorm_itr.
          f_equal. extensionality r0.
          rewrite SBRed.ret bind_ret_l.
          etrans; first hnorm_itr.
          symmetry; etrans; first hnorm_itr.
          rewrite /HelpingOn.try_run.
          rewrite !SRed.bind !SBRed.bind ?SRed.ret ?SBRed.ret
            ?bind_ret_l !bind_bind.
          rewrite ?bind_ret_l.
          reflexivity. }
	        exact H8. }
	      { exact (conj Hrs1 Hr1). }
	      * (* no selected request *)
	        rewrite list_insert_insert.
	        zprogress. gbase. eapply (CIH rt1 rs1); eauto.
	        eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelp
	          (rid, Done ret, (None, None))))]> tl),
	          _, _, _, _, reqmap; ss; esplits; eauto.
	        { rewrite list_fmap_insert //=. }
	        { rewrite list_fmap_insert //=. }
	        { eapply reqmap_rel_owner_phase; eauto. }
	        { intros i; destruct (decide (i = stid)); subst; cycle 1.
	          { intros ??? Hlookup_i.
	            rewrite list_lookup_insert_ne //= in Hlookup_i.
	            exact (Hlookup _ _ _ _ Hlookup_i). }
	          rewrite list_lookup_insert; ii; clarify. split; last done.
	          match goal with
	          | |- help_rel ?itr_s _ _ =>
	              assert (Howned :
	                helpee_done_owned_s N ret k_s = itr_s) by
	                apply helpee_done_owned_s_after_assume;
	              rewrite -Howned
	          end.
	          eapply help_rel_owner_prehelp_loop_owned
	            with (itr_s_before := helpee_done_s N ret k_s).
	          { apply owner_helping_done. }
	          { etrans; last apply owner_prehelp_loop_normal_t_eq.
	            rewrite /owner_prehelp_loop_normal_t
	              /HelpingOn.try_run.
	            fold (HelpingOn.prehelp_step mn N).
	            change (HelpingOn.prehelp mn N) with
	              (ITree.iter (HelpingOn.prehelp_step mn N) ()).
	            rewrite prehelp_step_unfold_fun.
	            rewrite ?interpV_bind ?SBRed.bind ?SRed.bind ?bind_bind.
	            rewrite ?interpV_ret ?SBRed.ret ?SRed.ret ?bind_ret_l.
	            rewrite ?interpV_tau ?SBRed.tau ?SRed.tau ?bind_tau.
	            rewrite ?SRed.bind ?SBRed.bind ?interpV_bind ?bind_bind.
	            rewrite ?SRed.ret ?SBRed.ret ?interpV_ret ?bind_ret_l.
	            rewrite !SBRed.tau !interpV_tau !bind_tau.
	            rewrite SRed.tau SBRed.tau interpV_tau bind_tau.
	            rewrite SRed.ret SBRed.ret interpV_ret bind_ret_l.
	            rewrite ?SBRed.ret ?interpV_ret ?bind_ret_l.
	            apply tau_ext.
	            rewrite interpV_bind.
	            rewrite SRed.tau SBRed.tau interpV_tau bind_tau.
	            apply tau_ext.
	            apply bind_extk. intros [].
	            rewrite interpV_bind.
	            apply bind_extk. intros oret.
	            reflexivity. }
	          exact H8. }
	        { exact (conj Hrs1 Hr1). }
	      + rewrite list_insert_insert. ghcNormT.
        rewrite /HelpingOn.try_run.
        eapply gsim_Choose_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros [ret0|]; rewrite list_insert_insert; ghcNormT.
        { eapply gsim_Guarantee_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros rt2 [Hrt2 Hupd].
          pose proof (res_rel_observe reqmap rt1 rs1 rid ret0 rt2
            (conj Hrs1 Hr1) Hupd) as [Hdone Hres2].
          assert (Hdone0 : reqmap !! rid = Some (Done ret)).
          { eapply reqmap_rel_Some; eauto. }
          rewrite Hdone0 in Hdone. inv Hdone.
          rewrite list_insert_insert. ghcNormT.

          rewrite {1}yield_namespace_unfold.
          eapply gsim_tau_src;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          rewrite list_insert_insert.
          eapply gsim_Choose_src;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          exists None. rewrite list_insert_insert. ghcNormS.

          zprogress. gbase. eapply (CIH rt2 rs1); eauto.
          eexists (<[stid := (_, _, None)]> tl), _, _, _, _, reqmap;
            esplits; eauto.
          { rewrite list_fmap_insert //=. }
          { rewrite list_fmap_insert //=. }
          { eapply reqmap_rel_done; eauto. }
          { intros i; destruct (decide (i = stid)); subst; cycle 1.
            { intros ??? Hlookup_i.
              rewrite list_lookup_insert_ne //= in Hlookup_i.
              exact (Hlookup _ _ _ _ Hlookup_i). }
            rewrite list_lookup_insert; ii; clarify. } }
        eapply gsim_Choose_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros N2; rewrite list_insert_insert; ghcNormT.
        eapply gsim_Choose_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros arg2; rewrite list_insert_insert; ghcNormT.
        eapply gsim_Guarantee_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros rt2 [Hrt2 Hupd].
        pose proof (res_rel_claim reqmap rt1 rs1 rid N2 arg2 rt2
          (conj Hrs1 Hr1) Hupd) as [Hpend _].
        assert (Hdone0 : reqmap !! rid = Some (Done ret)).
        { eapply reqmap_rel_Some; eauto. }
        congruence.
    - intros Hmtid; split; first done.
      intros mtidn_t stidn_t Hmtidn_t.
      exists mtidn_t, stidn_t; split; first done.
      intros rtp rsp Hrsfreeze Hrfreeze.
      rewrite !list_insert_insert. ghcNormS; ghcNormT.
      eapply map_Forall_insert_union_with with (k := SchI.v_tid)
        in Hst1 as Hsts; revert Hsts.
      repeat match goal with
      | Hvalid : map_Forall _ ?a
          |- context [base.insert ?k1 (Some ?v1) ?a] =>
          state_insert_simpl k1 v1 Hvalid
      end.
      intros Hsts. pose proof Hsts as Hstt.
      zprogress. gbase. eapply (CIH rtp rsp); eauto.
      eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelpResume
        (rid, Done ret, (None, None))))]> tl),
        _, _, _, _, reqmap; esplits; eauto.
      { rewrite list_fmap_insert //=. }
      { rewrite list_fmap_insert //=. }
      { eapply reqmap_rel_id; eauto. }
      { intros i; destruct (decide (i = stid)); subst; cycle 1.
        { intros ??? Hlookup_i.
          rewrite list_lookup_insert_ne //= in Hlookup_i.
          pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
          split; first exact Hrel_i.
          exact (thread_role_wf_switch
            stid stidn_t ths i no n Hwf_i). }
        rewrite list_lookup_insert; ii; clarify. split; last done.
        eapply help_rel_owner_prehelp_resume_done; eauto.
        { rewrite /helpee_done_s.
          rewrite SRed.bind option_Assume_sred.
          rewrite !SBRed.bind !bind_bind.
          reflexivity. } }
      { exact (conj Hrsfreeze Hrfreeze). }
  }
  all: match goal with
  | Hfalse : False |- ?G => exact (False_rect G Hfalse)
  end.
  Qed.
End HelpingOnOffOwner.
