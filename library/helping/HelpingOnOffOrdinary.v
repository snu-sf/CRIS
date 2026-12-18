From CRIS.common Require Import CRIS.
From CRIS.modules Require Import LMod SMod.
From CRIS.simulations.gsim Require Import
  GSim GSimAdequacy GSimTactics GSimAux GSimMod.
From CRIS.filter Require Import CallFilter.
From CRIS.scheduler Require Import SchHeader SchI SchA.
From CRIS.helping Require Export HelpingOnOffBase.
From CRIS.helping Require Import HelpingOnOffAux HelpingOnOffResource.

Section HelpingOnOffOrdinary.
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
  Local Notation msk_ctx := (msk_ctx mn).
  Local Notation run_s := (run_s mn jobs).
  Local Notation run_t := (run_t mn jobs).
  Local Notation help_s := (help_s mn).
  Local Notation help_t := (help_t mn jobs).
  Local Notation yield := (yield msk).
  Local Notation inner_spawn := (inner_spawn msk).
  Local Notation spawn := (spawn msk).
  Local Notation join := (join msk).
  Local Notation prog_s_run := (prog_s_run mn msk jobs).
  Local Notation prog_t_run := (prog_t_run mn msk jobs).
  Local Notation prog_s_help := (prog_s_help mn msk jobs).
  Local Notation prog_t_help := (prog_t_help mn msk jobs).
  Local Notation prog_s_yield := (prog_s_yield mn msk jobs).
  Local Notation prog_t_yield := (prog_t_yield mn msk jobs).
  Local Notation prog_s_inner_spawn :=
    (prog_s_inner_spawn mn msk jobs).
  Local Notation prog_t_inner_spawn :=
    (prog_t_inner_spawn mn msk jobs).
  Local Notation prog_s_spawn := (prog_s_spawn mn msk jobs).
  Local Notation prog_t_spawn := (prog_t_spawn mn msk jobs).
  Local Notation prog_s_join := (prog_s_join mn msk jobs).
  Local Notation prog_t_join := (prog_t_join mn msk jobs).
  Local Notation prog_s_prog_t := (prog_s_prog_t mn msk jobs).
  Local Notation reqmap_rel_pend_inprogress :=
    (reqmap_rel_pend_inprogress mn msk jobs).
  Local Notation reqmap_rel_insert_true :=
    (reqmap_rel_insert_true mn jobs).
  Local Notation inner_spawn_pend := (inner_spawn_pend msk).
  Local Notation join_pend := (join_pend msk).
  Local Notation helpee_inprogress_s :=
    (helpee_inprogress_s mn jobs).
  Local Notation helpee_inprogress_t :=
    (helpee_inprogress_t mn jobs).
  Local Notation helper_inprogress_t :=
    (helper_inprogress_t mn jobs).
  Local Notation owner_prehelp_resume_t :=
    (owner_prehelp_resume_t mn jobs).
  Local Notation owner_prehelp_help_t :=
    (owner_prehelp_help_t mn jobs).
  Local Notation helpee_done_s := (helpee_done_s mn).
  Local Notation helpee_inprogress_owned_s :=
    (helpee_inprogress_owned_s mn jobs).
  Local Notation prehelp_step_unfold_fun :=
    (prehelp_step_unfold_fun mn).
  Local Notation owner_prehelp_loop_normal_t :=
    (owner_prehelp_loop_normal_t mn jobs).
  Local Notation owner_prehelp_loop_normal_t_eq :=
    (owner_prehelp_loop_normal_t_eq mn jobs).
  Local Notation help_rel := (help_rel mn msk jobs).
  Local Notation help_rel_helpee_pending_steps :=
    (help_rel_helpee_pending_steps mn msk jobs).
  Local Notation gsim_Yield_tgt := (gsim_Yield_tgt mn msk jobs).
  Local Notation help_rel_call := (help_rel_call mn msk jobs).
  Local Notation help_rel_eq := (help_rel_eq mn msk jobs).
  Local Notation help_rel_helper_inprogress :=
    (help_rel_helper_inprogress mn msk jobs).
  Local Notation help_rel_inner_spawn :=
    (help_rel_inner_spawn mn msk jobs).
  Local Notation help_rel_job_loop :=
    (help_rel_job_loop mn msk jobs).
  Local Notation help_rel_join := (help_rel_join mn msk jobs).
  Local Notation help_rel_owner_prehelp_help_owned :=
    (help_rel_owner_prehelp_help_owned mn msk jobs).
  Local Notation help_rel_owner_prehelp_loop_owned :=
    (help_rel_owner_prehelp_loop_owned mn msk jobs).
  Local Notation help_rel_owner_prehelp_resume :=
    (help_rel_owner_prehelp_resume mn msk jobs).
  Local Notation help_rel_ret := (help_rel_ret mn msk jobs).
  Local Notation help_rel_terminate :=
    (help_rel_terminate mn msk jobs).

  Context (Hmsk : Helping.exports mn ⊆ msk).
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

  Lemma helping_sim_ordinary
      (rt rs : Σ) (f_t f_s : smj)
      (tl : list
        (itree (lmodE Σ) Any.t * itree (lmodE Σ) Any.t *
          option thread_role))
      (mtid stid : nat) (ths : list (nat * option SAny.t))
      (st_ctx : gmap key (option Any.t)) (reqmap : gmap nat help_state)
      (Hreqmap : reqmap_rel tl reqmap)
      (Hlookup :
        ∀ i itr_s itr_t no, tl !! i = Some (itr_s, itr_t, no) →
          help_rel itr_s itr_t no ∧
          thread_role_wf stid ths i no)
      (Hst1 Hst2 : map_Forall (const is_Some)
        ({[SchI.v_ths # ths↑; SchI.v_tid # mtid↑]} +# st_ctx))
      (Hres : res_rel reqmap rt rs)
      (Hrs : ✓ rs)
      (Hr : Own rs ⊢ |==> Own rt ∗ HelpAuth reqmap ∗ HelpRun reqmap)
      (itr_src itr_tgt : itree (lmodE Σ) Any.t)
      (Htid : tl !! stid = Some (itr_src, itr_tgt, None)) :
    helping_sim_goal mn msk jobs ctx r rt rs
      ({[SchI.v_ths # ths↑; SchI.v_tid # mtid↑]} +# st_ctx)
      ({[SchI.v_ths # ths↑; SchI.v_tid # mtid↑]} +# st_ctx)
      (stid, (fst ∘ fst <$> tl))
      (stid, (snd ∘ fst <$> tl)) f_t f_s.
  Proof.
    unfold helping_sim_goal.
    (* 1. No client case *)
    apply lookup_lt_Some in Htid as Hstid_cur_length.
    pose proof Htid as Htid'.
    apply Hlookup in Htid' as [Hcase _].
    inv Hcase.

    { (* Return case *)
      giter_s; giter_t; rewrite /= ?list_lookup_fmap Htid /=.
      gstep_s; gstep_t; gcNormS; gcNormT.
      des_ifs; ss.
      { rewrite /LModTr.interp_stateE ?interp_state_ret; ired.
        gstep; econs; econs; ss.
      }
      rewrite /triggerUB; ss; gstep_s; ss.
    }


    { (* event from ctx *)
      rename itr into itr_c.
      ides itr_c.
      { (* ret *)
        congruence.
      }
      { (* tau *)
        eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        zprogress.
        gbase. eapply CIH; eauto.
        eexists (<[stid := (_, _, None)]> tl); ss; esplits; eauto.
        { rewrite list_fmap_insert //=. }
        { rewrite list_fmap_insert //=. }
        { eapply reqmap_rel_id; eauto. }
        { intros i; destruct (decide (i = stid)); subst; cycle 1.
          { intros ??? Hlookup_i.
            rewrite list_lookup_insert_ne //= in Hlookup_i.
            pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
            split; first exact Hrel_i.
            exact Hwf_i.
          }
          { rewrite list_lookup_insert; ii; clarify. split; ss.
            ides t0; try by eapply help_rel_eq; eauto.
            by rewrite ?SBRed.ret; ired.
          }
        }
      }
      (* events *)
      rewrite SBRed.vis in Htid; des_ifs; cycle 1.
      { eapply gsim_Take_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|ss]. }
      rename Heq into Hmsk2.
      destruct e as [e|[e|[e|e]]]; rewrite vis_trigger in Htid.
      { (* agE *)
        destruct e as [P|x|Q].
        { (* Assume *)
          eapply gsim_Assume_both_view;
            [lookup_tac; s; do 2 f_equal; hnorm_itr
            |lookup_tac; s; do 2 f_equal; hnorm_itr
            |exact Hrs|exact Hr|].
          intros rt1 rs1 Hrs1 Hr1.
          zprogress.
          gbase. eapply (CIH rt1 rs1); try by des; et.
          eexists (<[stid := (_, _, None)]> tl), _, _, _, _, reqmap;
            ss; esplits; eauto.
          { rewrite list_fmap_insert //=. }
          { rewrite list_fmap_insert //=. }
          { eapply reqmap_rel_id; eauto. }
          { intros i; destruct (decide (i = stid)); subst; cycle 1.
            { intros ??? Hlookup_i.
              rewrite list_lookup_insert_ne //= in Hlookup_i.
              pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
              split; first exact Hrel_i.
              exact Hwf_i.
            }
            { rewrite list_lookup_insert; ii; clarify. split; ss.
              ired; ides (k ()); try by eapply help_rel_eq; eauto.
              by rewrite ?SBRed.ret; ired.
            }
          }
          { exact (conj Hrs1 Hr1). }
        }
        { (* AssumeRes *)
          eapply gsim_AssumeRes_both_view;
            [lookup_tac; s; do 2 f_equal; hnorm_itr
            |lookup_tac; s; do 2 f_equal; hnorm_itr
            |exact Hrs|exact Hr|].
          intros Hx Hrx.
          zprogress.
          gbase. eapply (CIH (x ⋅ rt) (x ⋅ rs)); try by des.
          eexists (<[stid := (_, _, None)]> tl), _, _, _, _, reqmap;
            ss; esplits; eauto.
          { rewrite list_fmap_insert //=. }
          { rewrite list_fmap_insert //=. }
          { eapply reqmap_rel_id; eauto. }
          { intros i; destruct (decide (i = stid)); subst; cycle 1.
            { intros ???; rewrite list_lookup_insert_ne //=; apply Hlookup. }
            { rewrite list_lookup_insert; ii; clarify. split; ss.
              ired; ides (k ()); try by eapply help_rel_eq; eauto.
              by rewrite ?SBRed.ret; ired.
            }
          }
          { exact (conj Hx Hrx). }
        }
        { (* Guarantee *)
          eapply gsim_Guarantee_both_view;
            [lookup_tac; s; do 2 f_equal; hnorm_itr
            |lookup_tac; s; do 2 f_equal; hnorm_itr
            |exact Hrs|exact Hr|].
          intros rt1 rs1 Hrs1 Hr1.
          zprogress.
          gbase. eapply (CIH rt1 rs1); try by des; et.
          eexists (<[stid := (_, _, None)]> tl), _, _, _, _, reqmap;
            ss; esplits; eauto.
          { rewrite list_fmap_insert //=. }
          { rewrite list_fmap_insert //=. }
          { eapply reqmap_rel_id; eauto. }
          { intros i; destruct (decide (i = stid)); subst; cycle 1.
            { intros ???; rewrite list_lookup_insert_ne //=; apply Hlookup. }
            { rewrite list_lookup_insert; ii; clarify. split; ss.
              ired; ides (k ()); try by eapply help_rel_eq; eauto.
              by rewrite ?SBRed.ret; ired.
            }
          }
          { exact (conj Hrs1 Hr1). }
        }
      }
      { (* callE *)
        destruct e as [fn args| | | ].
        { (* call *)
          eapply gsim_Call_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          eapply gsim_Call_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          zprogress.
          hexploit (prog_s_prog_t fn ctx rs rt); eauto;
            intros [[-> ->]|Hprog].
          { s; giter_s. ired. rewrite list_lookup_insert /=. gstep_s; done.
            rewrite length_fmap //.
          }
          gbase. eapply (CIH rt rs); try by des.
          eexists (<[stid := (_, _, None)]> tl); ss; esplits; auto.
          { rewrite list_fmap_insert //=. }
          { rewrite list_fmap_insert //=. }
          { eapply reqmap_rel_id; eauto. }
          { intros i; destruct (decide (i = stid)); subst; cycle 1.
            { intros ???; rewrite list_lookup_insert_ne //=; apply Hlookup. }
            { rewrite list_lookup_insert; ii; clarify. split; ss.
              destruct Hprog as [Hprog|Hprog].
              { eapply help_rel_call; eauto.
                { des; subst; rewrite elem_of_union; left; set_unfold; [left|right]; done. }
                { i; ired; rewrite -?bind_tau -?SBRed.tau. eapply help_rel_eq; auto. }
              }
              destruct Hprog as [Hprog|Hprog].
              { eapply help_rel_call; eauto.
                { des; subst; rewrite elem_of_union; right; done. }
                { i; ired; rewrite -?bind_tau -?SBRed.tau. eapply help_rel_eq; auto. }
              }
              destruct Hprog as [? [-> [msk1 [bd1 [-> ?]]]]]; s; unfold_trans; ired.
              rewrite -?interpV_bind.
              ides (bd1 args).
              { rewrite ?SBRed.ret; ired. rewrite -?bind_tau -?SBRed.tau.
                eapply help_rel_eq; eauto.
              }
              { eapply help_rel_eq; eauto.
                ss. grind. rewrite -?bind_tau -!SBRed.tau; eapply help_rel_eq; eauto.
              }
              { eapply help_rel_eq; eauto.
                ss. grind. rewrite -?bind_tau -!SBRed.tau; eapply help_rel_eq; eauto.
              }
            }
          }
          { exact Hres. }
        }
        { (* spawn *)
          eapply gsim_Spawn_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          eapply gsim_Spawn_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          hexploit (prog_s_prog_t fn ctx rs rt); eauto;
            intros [[-> ?]|Hprog]; s.
          { s. gstep_s; done. }
          assert (Htemp : ∃ bds bdt, prog_s ctx rs fn = Some (λ x, ⇓cris (bds x)) ∧
            prog_t ctx rt fn = Some (λ x, ⇓cris (bdt x))).
          { des; esplits; eauto; rewrite ?Hprog1 ?Hprog0 //. }
          destruct Htemp as [bds [bdt [Hprog1 Hprog2]]]; rewrite Hprog1 Hprog2; s; ired.
          zprogress. gbase.
          eapply (CIH rt rs); try by des.
          eexists ((<[stid := (_, _, None)]> tl) ++ [(_, _, None)]); ss.
          esplits; eauto.
          { rewrite ?fmap_app list_fmap_insert //=. }
          { rewrite ?fmap_app list_fmap_insert //=. }
          { eapply reqmap_rel_append; eauto.
            eapply reqmap_rel_id; eauto.
          }
          { intros i; destruct (decide (i = length tl)); subst.
            { intros ???; rewrite lookup_app_r // ?length_insert; try lia.
              rewrite Nat.sub_diag /=; intros Heq; inv Heq.
              split; ss.
              destruct Hprog as [Hprog|Hprog].
              { eapply (help_rel_call _ _ (λ a, Ret a) (λ a, Ret a)
                  ctx rs rt fn args); eauto.
                { rewrite elem_of_union; left; des; subst; set_unfold; auto. }
                { rewrite Hprog1 /=; ired; etrans; first apply bind_ret_r_rev; grind;
                    auto using interpV_ret. }
                { rewrite Hprog2 /=; ired; etrans; first apply bind_ret_r_rev; grind;
                    auto using interpV_ret. }
                { i; rewrite ?interpV_ret; econs; auto. }
              }
              destruct Hprog as [[? Hprog]|Hprog].
              { eapply (help_rel_call _ _ (λ a, Ret a) (λ a, Ret a)
                  ctx rs rt fn args); eauto.
                { rewrite elem_of_union; right; set_unfold; auto. }
                { rewrite Hprog1 /=; ired; etrans; first apply bind_ret_r_rev; grind;
                    auto using interpV_ret. }
                { rewrite Hprog2 /=; ired; etrans; first apply bind_ret_r_rev; grind;
                    auto using interpV_ret. }
                { i; rewrite ?interpV_ret; econs; auto. }
              }
              revert Hprog1 Hprog2.
              destruct Hprog as [? [-> [? [bd1 [-> ?]]]]]; unfold_trans.
              intros temp1%Some_inj; rewrite -(func_ext_rev args temp1).
              intros temp2%Some_inj; rewrite -(func_ext_rev args temp2).
              ides (bd1 args).
              { rewrite !SBRed.ret !interpV_ret; econs; eauto. }
              { eapply (help_rel_eq); try by grind.
                i; s; rewrite ?interpV_ret; econs; eauto.
              }
              { eapply (help_rel_eq); try by grind.
                i; s; rewrite ?interpV_ret; econs; eauto.
              }
            }
            destruct (decide (i = stid)); subst.
            { intros ???; rewrite -insert_app_l // list_lookup_insert // ?length_app; try lia.
              intros EQ; clarify.
              split; ss.
              rewrite ?length_fmap.
              ides (k (length tl)).
              { rewrite ?SBRed.ret ?interpV_ret; ired; auto. }
              { eapply (help_rel_eq); eauto. }
              { eapply (help_rel_eq); eauto. }
            }
            rewrite -insert_app_l // list_lookup_insert_ne //.
            intros ??? [[Hilen Hi]|[??]]%lookup_snoc_Some; last clarify.
            apply Hlookup; eauto.
          }
        }
        { (* yield *)
          eapply gsim_Yield_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          eapply GSimAux.gsim_Yield_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          ghcNormS; ghcNormT.
          zprogress.
          gbase. eapply (CIH rt rs); try by des.
          eexists (<[stid := (_, _, None)]> tl); ss; esplits; eauto.
          { rewrite list_fmap_insert //=. }
          { rewrite list_fmap_insert //=. }
          { eapply reqmap_rel_id; eauto. }
          { intros i; destruct (decide (i = stid)); subst; cycle 1.
            { intros ??? Hlookup_i.
              rewrite list_lookup_insert_ne //= in Hlookup_i.
              pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
              split; first exact Hrel_i.
              exact (thread_role_wf_switch stid tid ths i no n Hwf_i).
            }
            { rewrite list_lookup_insert; ii; clarify. ired. split; ss.
              ides (k ()).
              { rewrite ?SBRed.ret ?interpV_ret; ired; eauto. }
              { eapply (help_rel_eq); eauto. }
              { eapply (help_rel_eq); eauto. }
            }
          }
        }
        { (* gettid *)
          eapply gsim_GetTid_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          eapply gsim_GetTid_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.

          zprogress.
          gbase. eapply (CIH rt rs); try by des.
          eexists (<[stid := (_, _, None)]> tl); ss; esplits; eauto.
          { rewrite list_fmap_insert //=. }
          { rewrite list_fmap_insert //=. }
          { eapply reqmap_rel_id; eauto. }
          { intros i; destruct (decide (i = stid)); subst; cycle 1.
            { intros ???; rewrite list_lookup_insert_ne //=; apply Hlookup. }
            { rewrite list_lookup_insert; ii; clarify. split; ss. ired.
              ides (k stid).
              { rewrite ?SBRed.ret ?interpV_ret; ired; eauto. }
              { eapply (help_rel_eq); eauto. }
              { eapply (help_rel_eq); eauto. }
            }
          }
        }
      }
      { (* pgE *)
        destruct e as [key val|key].
        { (* sPut *)
          eapply gsim_SPut_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
          eapply gsim_SPut_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.

          match goal with | A : msk_ctx ?a |- _ => rename A into Hmskctx end.
          bsimpl. apply Hmskctx in Hmsk2; set_unfold in Hmsk2.
          rewrite !insert_union_with_r; cycle 1.
          { rewrite ?lookup_insert_ne //; ii; clarify; ss; eauto. }

          ghcNormS; ghcNormT.
          zprogress. gbase.
          eapply (CIH rt rs); try by des.
          eexists (<[stid := (_, _, None)]> tl); ss; esplits; eauto.
          { rewrite list_fmap_insert //=. }
          { rewrite list_fmap_insert //=. }
          { eapply reqmap_rel_id; eauto. }
          { intros i; destruct (decide (i = stid)); subst; cycle 1.
            { intros ???; rewrite list_lookup_insert_ne //=; apply Hlookup. }
            { rewrite list_lookup_insert; ii; clarify. split; ss. ired.
              ides (k ()).
              { rewrite ?SBRed.ret ?interpV_ret; ired; eauto. }
              { eapply (help_rel_eq); eauto. }
              { eapply (help_rel_eq); eauto. }
            }
          }
          { eapply map_Forall_union_with; cycle 1.
            { split.
              { eapply map_Forall_union_with_inv in Hst1 as ?; des; eauto. }
              { eapply map_Forall_insert_2; ss.
                eapply map_Forall_union_with_inv in Hst1 as ?; des; eauto.
              }
            }
            eapply map_Forall_union_with_inv_gen in Hst1.
            set_solver+Hmsk2 Hst1.
          }
          { eapply map_Forall_union_with; cycle 1.
            { split.
              { eapply map_Forall_union_with_inv in Hst2 as ?; des; eauto. }
              { eapply map_Forall_insert_2; ss.
                eapply map_Forall_union_with_inv in Hst2 as ?; des; eauto.
              }
            }
            eapply map_Forall_union_with_inv_gen in Hst2; revert Hst2.
            rewrite ?dom_union_with ?dom_insert ?dom_empty; i.
            set_solver+Hmsk2 Hst2.
          }
        }
        { (* sGet *)
          eapply gsim_SGet_tgt; auto; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          eapply gsim_SGet_src; auto; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          ghcNormS; ghcNormT.
          match goal with | A : msk_ctx ?a |- _ => rename A into Hmskctx end.
          bsimpl. apply Hmskctx in Hmsk2; set_unfold in Hmsk2.
          rewrite ?lookup_union_with ?lookup_insert_ne //; ii; clarify; ss; eauto.
          rewrite ?lookup_empty /=; ired.
          zprogress. gbase.
          eapply (CIH rt rs); try by des.
          eexists (<[stid := (_, _, None)]> tl); ss; esplits; eauto.
          { rewrite list_fmap_insert //=. }
          { rewrite list_fmap_insert //=. }
          { eapply reqmap_rel_id; eauto. }
          { intros i; destruct (decide (i = stid)); subst; cycle 1.
            { intros ???; rewrite list_lookup_insert_ne //=; apply Hlookup. }
            { rewrite list_lookup_insert; ii; clarify. split; ss. ired.
              set (temp := default _ _); ides (k temp).
              { rewrite ?SBRed.ret ?interpV_ret; ired; eauto. }
              { eapply (help_rel_eq); eauto. }
              { eapply (help_rel_eq); eauto. }
            }
          }
        }
      }
      { (* coreE *)
        destruct e as [X|X|? ? fn args].
        { (* Choose *)
          eapply gsim_Choose_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|]. intros x.
          eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|]. exists x.
          zprogress.
          gbase. eapply (CIH rt rs); try by des.
          eexists (<[stid := (_, _, None)]> tl); ss; esplits; eauto.
          { rewrite list_fmap_insert //=. }
          { rewrite list_fmap_insert //=. }
          { eapply reqmap_rel_id; eauto. }
          { intros i; destruct (decide (i = stid)); subst; cycle 1.
            { intros ???; rewrite list_lookup_insert_ne //=; apply Hlookup. }
            { rewrite list_lookup_insert; ii; clarify. split; ss.
              ired; ides (k x); try by eapply help_rel_eq; eauto.
              by rewrite ?SBRed.ret; ired.
            }
          }
        }
        { (* Take *)
          eapply gsim_Take_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|]. intros x.
          eapply gsim_Take_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|]. exists x.
          zprogress.
          gbase. eapply (CIH rt rs); try by des.
          eexists (<[stid := (_, _, None)]> tl); ss; esplits; eauto.
          { rewrite list_fmap_insert //=. }
          { rewrite list_fmap_insert //=. }
          { eapply reqmap_rel_id; eauto. }
          { intros i; destruct (decide (i = stid)); subst; cycle 1.
            { intros ???; rewrite list_lookup_insert_ne //=; apply Hlookup. }
            { rewrite list_lookup_insert; ii; clarify. split; ss.
              ired; ides (k x); try by eapply help_rel_eq; eauto.
              by rewrite ?SBRed.ret; ired.
            }
          }
        }
        { (* IO *)
          eapply gsim_IO; (try by lookup_tac; s; do 2 f_equal; hnorm_itr). intros ret; s.
          ghcNormS; ghcNormT.
          zprogress. gbase. eapply (CIH rt rs); try by des.
          eexists (<[stid := (_, _, None)]> tl); ss; esplits; eauto.
          { rewrite list_fmap_insert //=. }
          { rewrite list_fmap_insert //=. }
          { eapply reqmap_rel_id; eauto. }
          { intros i; destruct (decide (i = stid)); subst; cycle 1.
            { intros ???; rewrite list_lookup_insert_ne //=; apply Hlookup. }
            { rewrite list_lookup_insert; ii; clarify. split; ss.
              ired; ides (k ret); try by eapply help_rel_eq; eauto.
              by rewrite ?SBRed.ret; ired.
            }
          }
        }
      }
    }
    { (* call case *)
      match goal with | A : _ ∈ _ |- _ => rename A into Hfn end.
      set_unfold in Hfn; des; clarify.
      { (* Helping.run *)
        revert Htid; rewrite prog_s_run ?prog_t_run; eauto using wf_src; s; ired.
        rewrite /run_s /run_t -!interpV_bind; intros Htid.
        revert Htid; rewrite /HelpingOff.run /HelpingOn.run; intros Htid.
        eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        destruct (arg ↓) as [[Nhelpee j]|];
          [|eapply gsim_Take_src with (X := False);
             [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss]; s.
        ghcNormS. ghcNormT.

        (* The target allocates a fresh private-protocol ticket. *)
        set (rid := fresh (dom reqmap)).
        assert (Hfresh : reqmap !! rid = None).
        { apply not_elem_of_dom. subst rid. apply is_fresh. }
        eapply gsim_Take_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        exists rid. rewrite list_insert_insert. ghcNormT.
        pose proof (res_rel_issue reqmap rt rs rid Nhelpee j Hfresh Hres)
          as [rt1 [Hrt1 [Hissue Hres1]]].
        eapply gsim_Assume_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        exists rt1; splits; [exact Hrt1|exact Hissue|].
        rewrite list_insert_insert. ghcNormT.
        pose proof Hres1 as [Hrsp Hrp].

        rewrite unfold_iter; ghcNormS.
        rewrite /HelpingOn.prehelp unfold_iter /HelpingOn.prehelp_step.
        ghcNormT.
        eapply gsim_Yield_tgt; (eauto using wf_src);
          (try by lookup_tac; s; do 2 f_equal; hnorm_itr).
        { rewrite !list_insert_insert. ghcNormS. ghcNormT.
          eapply gsim_Choose_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
	          intros again. destruct again.
	          { (* prehelp *)
	            rewrite list_insert_insert. ghcNormT.
	            eapply gsim_Choose_tgt;
	              [lookup_tac; s; do 2 f_equal; hnorm_itr|].
	            intros selected. destruct selected.
	            - (* selected request *)
	            rewrite list_insert_insert. ghcNormT.
	            zprogress. gbase. eapply (CIH rt1 rs); eauto.
            eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelp
              (rid, Pend Nhelpee j, (None, None))))]> tl),
              _, _, _, _, (<[rid:=Pend Nhelpee j]> reqmap);
              ss; esplits; eauto.
            { rewrite list_fmap_insert //=. }
            { rewrite list_fmap_insert //=. }
            { eapply reqmap_rel_insert_true;
                first apply is_fresh; eauto. }
            { intros i; destruct (decide (i = stid)); subst; cycle 1.
              { intros ??? Hlookup_i.
                rewrite list_lookup_insert_ne //= in Hlookup_i.
                exact (Hlookup _ _ _ _ Hlookup_i). }
              rewrite list_lookup_insert; ii; clarify. split; last done.
              eapply help_rel_owner_prehelp_help_owned
                with (itr_s_before :=
                    helpee_inprogress_s Nhelpee j ktr_s)
                  (itr_s_owned :=
                    helpee_inprogress_owned_s Nhelpee j ktr_s).
              { apply owner_helping_pend. }
              { rewrite /helpee_inprogress_owned_s
                  yield_namespace_unfold /yield_namespace_step.
                reflexivity. }
              { rewrite /owner_prehelp_help_t. f_equal.
                fold (HelpingOn.prehelp_step mn Nhelpee).
                change (HelpingOn.prehelp mn Nhelpee) with
                  (ITree.iter
                    (HelpingOn.prehelp_step mn Nhelpee) ()).
                rewrite !SRed.bind !SBRed.bind ?SRed.ret ?SBRed.ret
                  ?bind_ret_l !bind_bind.
                rewrite SRed.call SBRed.tau.
                change (SModTr.HoareCall
                  (∅.1 !! funid (Helping.help mn)) None
                  (Helping.help mn) Nhelpee↑) with
                  ((trigger (Call (Helping.help mn) Nhelpee↑)) :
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
	              exact H5.
	            }
	            - (* no selected request *)
	              rewrite list_insert_insert.
	              zprogress. gbase. eapply (CIH rt1 rs); eauto.
	              eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelp
	                (rid, Pend Nhelpee j, (None, None))))]> tl),
	                _, _, _, _, (<[rid:=Pend Nhelpee j]> reqmap);
	                ss; esplits; eauto.
	              { rewrite list_fmap_insert //=. }
	              { rewrite list_fmap_insert //=. }
	              { eapply reqmap_rel_insert_true;
	                  first apply is_fresh; eauto. }
	              { intros i; destruct (decide (i = stid)); subst; cycle 1.
	                { intros ??? Hlookup_i.
	                  rewrite list_lookup_insert_ne //= in Hlookup_i.
	                  exact (Hlookup _ _ _ _ Hlookup_i). }
	                rewrite list_lookup_insert; ii; clarify. split; last done.
	                match goal with
	                | |- help_rel ?itr_s _ _ =>
	                    assert (Howned :
	                      helpee_inprogress_owned_s Nhelpee j ktr_s =
	                        itr_s) by
	                      (rewrite /helpee_inprogress_owned_s
	                        yield_namespace_unfold /yield_namespace_step;
	                        reflexivity);
	                    rewrite -Howned
	                end.
	                eapply help_rel_owner_prehelp_loop_owned
	                  with (itr_s_before :=
	                    helpee_inprogress_s Nhelpee j ktr_s).
	                { apply owner_helping_pend. }
	                { etrans; last apply owner_prehelp_loop_normal_t_eq.
	                  rewrite /owner_prehelp_loop_normal_t
	                    /HelpingOn.try_run.
	                  fold (HelpingOn.prehelp_step mn Nhelpee).
	                  change (HelpingOn.prehelp mn Nhelpee) with
	                    (ITree.iter
	                      (HelpingOn.prehelp_step mn Nhelpee) ()).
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
	                exact H5. }
	          }
	          { (* self-help *)
          rewrite list_insert_insert. ghcNormT. rewrite /try_run.

          (* Pend -> InProgress *)
          eapply gsim_Choose_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros [ret0|]; rewrite list_insert_insert; ghcNormT.
          { eapply gsim_Guarantee_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
            intros rt2 [Hrt2 Hupd].
            pose proof (res_rel_observe (<[rid:=Pend Nhelpee j]> reqmap)
              rt1 rs rid ret0 rt2 Hres1 Hupd) as [Hdone _].
            rewrite lookup_insert in Hdone. congruence.
          }
          eapply gsim_Choose_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros N2; rewrite list_insert_insert; ghcNormT.
          eapply gsim_Choose_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros arg2; rewrite list_insert_insert; ghcNormT.
          eapply gsim_Guarantee_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros rt2 [Hrt2 Hupd].
          pose proof (res_rel_claim (<[rid:=Pend Nhelpee j]> reqmap)
            rt1 rs rid N2 arg2 rt2 Hres1 Hupd) as [Hpend Hres2].
          rewrite lookup_insert in Hpend.
          injection Hpend as HN Harg. subst N2. subst arg2.
          rewrite insert_insert in Hres2.
          rewrite list_insert_insert. ghcNormT.
          pose proof Hres2 as [Hrs2 Hr2].

          generalize j at 1 2.
          revert Hrs2 Hr2; generalize rt2 rs.
          gcofix CIH2.
          clear dependent rt1 rt2.
          intros rt1 rs1 Hrs1 Hr1 j1. zprogress.
          rewrite unfold_iter.
          eapply gsim_Yield_tgt; eauto using wf_src;
            (try by lookup_tac; s; do 2 f_equal; hnorm_itr).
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
              rewrite {1}unfold_iter. ghcNormS. gbase.
              eapply (CIH2 rt2 rs2 Hrs2 Hr2 j2); eauto.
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
            pose proof (res_rel_publish (<[rid:=InProgress]> reqmap)
              rt2 rs2 rid ret1 Hip (conj Hrs2 Hr2))
              as [rt3 [Hrt3 [Hupd3 Hres3]]].
            rewrite insert_insert in Hres3.
            eapply gsim_Assume_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
            exists rt3; splits; [exact Hrt3|exact Hupd3|].
            rewrite list_insert_insert. ghcNormT.

            gbase. eapply (CIH rt3 rs2); try by des; eauto.
            eexists (<[stid := (_, _, None)]> tl), _, _, _, _,
              (<[rid:=Done ret1]> reqmap); ss; esplits; eauto.
            { rewrite list_fmap_insert //=. }
            { rewrite list_fmap_insert //=. }
            { eapply reqmap_rel_insert_false; first apply is_fresh. eapply reqmap_rel_id; eauto. }
            { intros i; destruct (decide (i = stid)); subst; cycle 1.
              { intros ???; rewrite list_lookup_insert_ne //=; apply Hlookup. }
              { rewrite list_lookup_insert; ii; clarify. }
            }
          }

          (* freeze during job execution *)
          intros Hmtid; split; first done.
          intros mtidn_t stidn_t Hmtidn_t; exists mtidn_t, stidn_t; split; first done.
          intros rtf rsf Hrsf Hrf.
          rewrite !list_insert_insert. ghcNormS; ghcNormT.
          eapply map_Forall_insert_union_with with (k:=SchI.v_tid) in Hst1 as Hsts2; revert Hsts2.
          repeat match goal with
          | H : map_Forall _ ?a |- context [base.insert ?k1 (Some ?v1) ?a] =>
            state_insert_simpl k1 v1 H
          end.
          intros Hsts2.
          pose proof Hsts2 as Hstt4.
          zprogress. gbase. eapply (CIH rtf rsf); eauto.
          eexists (<[stid := (_, _, Some (ThreadOwner OwnerActive
            (rid, InProgress, (None, None))))]> tl),
            _, _, _, _, (<[rid:=InProgress]> reqmap); esplits; eauto.
            { rewrite list_fmap_insert //=. }
            { rewrite list_fmap_insert //=. }
            { eapply reqmap_rel_insert_true; first apply is_fresh; eauto. }
          { intros i; destruct (decide (i = stid)); subst; cycle 1.
            { intros ??? Hlookup_i.
              rewrite list_lookup_insert_ne //= in Hlookup_i.
              pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
              split; first exact Hrel_i.
              exact (thread_role_wf_switch stid stidn_t ths i no n Hwf_i).
            }
            { rewrite list_lookup_insert; ii; clarify. split.
              { eapply (help_rel_job_loop j1 Nhelpee); eauto.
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
          { exact (conj Hrsf Hrf). }
        }

        }

        (* freeze before the prehelp choice *)
        intros Hmtid; split; first done.
        intros mtidn_t stidn_t Hmtidn_t; exists mtidn_t, stidn_t; split; first done.
        intros rtp rsp Hrsfreeze Hrfreeze.
        rewrite !list_insert_insert. ghcNormS; ghcNormT.
        eapply map_Forall_insert_union_with with (k:=SchI.v_tid) in Hst1 as Hsts; revert Hsts.
        repeat match goal with
        | H : map_Forall _ ?a |- context [base.insert ?k1 (Some ?v1) ?a] =>
          state_insert_simpl k1 v1 H
        end.
        intros Hsts.
        pose proof Hsts as Hstt.
        zprogress. gbase. eapply (CIH rtp rsp); eauto.
        eexists (<[stid := (_, _, Some (ThreadOwner OwnerPrehelpResume
          (rid, Pend Nhelpee j, (None, None))))]> tl),
          _, _, _, _, (<[rid:=Pend Nhelpee j]> reqmap); esplits; eauto.
        { rewrite list_fmap_insert //=. }
        { rewrite list_fmap_insert //=. }
        { eapply reqmap_rel_insert_true; first apply is_fresh; eauto. }
        { intros i; destruct (decide (i = stid)); subst; cycle 1.
          { intros ??? Hlookup_i.
            rewrite list_lookup_insert_ne //= in Hlookup_i.
            pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
            split; first exact Hrel_i.
            exact (thread_role_wf_switch stid stidn_t ths i no n Hwf_i).
          }
          { rewrite list_lookup_insert; ii; clarify.
            split.
            { eapply help_rel_owner_prehelp_resume; eauto.
              { rewrite /helpee_inprogress_s. f_equal.
                repeat (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
              }
              { rewrite /owner_prehelp_resume_t. f_equal.
                fold (HelpingOn.prehelp_step mn Nhelpee).
                change (HelpingOn.prehelp mn Nhelpee) with
                  (ITree.iter (HelpingOn.prehelp_step mn Nhelpee) ()).
                rewrite !SRed.bind !SBRed.bind ?SRed.ret ?SBRed.ret
                  ?bind_ret_l !bind_bind.
                reflexivity.
              }
            }
            apply list_lookup_fmap_Some in Hmtid as [[? ?] [? ?]]; clarify.
            rewrite /thread_role_wf /=. esplits; eauto.
          }
        }
        { exact (conj Hrsfreeze Hrfreeze). }
      }
      { (* Helping.help *)
        revert Htid; rewrite prog_s_help ?prog_t_help; eauto using wf_src; s; ired.
        rewrite /help_s /help_t -!interpV_bind /HelpingOff.help /HelpingOn.help; intros Htid.
        eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].

        destruct Any.downcast as [Nhelper|]; s; ghcNormS; cycle 1.
        { eapply gsim_Take_src with (X := False);
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss. }
        ghcNormT.
        eapply gsim_Choose_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros rid.
        rewrite list_insert_insert. ghcNormT.
        eapply gsim_Choose_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros [ret_done|].
        1: {
          rewrite list_insert_insert. ghcNormT.
          eapply gsim_Guarantee_tgt;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          intros rt2 [Hrt2 Hobserve].
          pose proof (res_rel_observe reqmap rt rs rid ret_done rt2
            Hres Hobserve) as [_ Hres2].
          rewrite list_insert_insert. ghcNormT.
          rewrite {1}yield_namespace_unfold.
          eapply gsim_tau_src;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          rewrite list_insert_insert.
          eapply gsim_Choose_src;
            [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          exists None. rewrite list_insert_insert. ghcNormS.
          zprogress. gbase. eapply (CIH rt2 rs); eauto.
          eexists (<[stid := (⇓cris (ktr_s (tt↑)),
            ⇓cris (ktr_t (tt↑)), None)]> tl), _, _, _, _, reqmap.
          esplits; eauto.
          { rewrite list_fmap_insert //=. }
          { rewrite list_fmap_insert //=. }
          { eapply reqmap_rel_id; eauto. }
          { intros i; destruct (decide (i = stid)); subst; cycle 1.
            { intros ??? Hlookup_i.
              rewrite list_lookup_insert_ne //= in Hlookup_i.
              exact (Hlookup _ _ _ _ Hlookup_i). }
            rewrite list_lookup_insert; ii; clarify. }
        }
        rewrite list_insert_insert. ghcNormT.
        eapply gsim_Choose_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros Nhelpee.
        rewrite list_insert_insert. ghcNormT.
        eapply gsim_Choose_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|]. intros arghelp.
        rewrite list_insert_insert. ghcNormT.
        eapply gsim_Guarantee_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros rt0 [Hrt0 Hclaim].
        pose proof (res_rel_claim reqmap rt rs rid Nhelpee arghelp rt0 Hres Hclaim)
          as [Hrid Hres0].
        pose proof Hres0 as [Hrs0 Hr0].
        rewrite list_insert_insert. ghcNormT.

        (* go for help *)
        pose proof Hrid as Hrid'.
        eapply reqmap_rel_Some_2 in Hrid' as
          [stid_helpee [i_s [i_t [phase_helpee
            [incoming [outgoing Hhelpee]]]]]]; eauto.
        eapply Hlookup in Hhelpee as Hhelpee'.
        destruct Hhelpee' as [Hhelpee' Hhelpee_wf].
        assert (Hneq : stid_helpee ≠ stid).
        { intros ->. rewrite Htid in Hhelpee. discriminate. }
        assert (Hhelpee_scheduled :
          ∃ mtid_helpee ro_helpee,
            ths !! mtid_helpee = Some (stid_helpee, ro_helpee)).
        { destruct phase_helpee; simpl in Hhelpee_wf.
          - exact Hhelpee_wf.
          - destruct Hhelpee_wf as [-> _]. contradiction.
          - exact Hhelpee_wf.
        }
        destruct Hhelpee_scheduled as
          [mtid_helpee [ro_helpee Hthshelpee]].
        pose proof (help_rel_helpee_pending_steps phase_helpee Nhelpee
          rid arghelp incoming outgoing i_s i_t Hhelpee') as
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

        (* handle source yield *)
        rewrite yield_namespace_unfold.
        eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        rewrite list_insert_insert.
        eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        exists (Some true). rewrite list_insert_insert. ghcNormS.
        rewrite !option_Guarantee_sred.
        eapply gsim_option_Guarantee_both_view;
          [lookup_tac; do 2 f_equal
          |lookup_tac; do 2 f_equal
          |exact Hrs0|exact Hr0|].
        rewrite !list_insert_insert. intros rt1 rs1 Hrs1 Hr1.
        ghcNormS; rewrite lookup_empty.
        eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        rewrite list_insert_insert.

        eapply gsim_Call_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|rewrite list_insert_insert].
        rewrite prog_s_yield; auto using wf_src.
        rewrite /yield /SchI.yield /cfunU /fbody_trivial; ired.
        rewrite -interpV_bind.
        eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|rewrite list_insert_insert].
        ghcNormS.

        eapply gsim_SGet_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
        rewrite list_insert_insert.
        match goal with | |- context[?st !! ?k] => state_lookup_simpl st k Hst1 end.

        eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        rewrite list_insert_insert.
        eapply gsim_GetTid_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert.

        eapply gsim_SGet_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
        rewrite list_insert_insert.
        match goal with | |- context[?st !! ?k] => state_lookup_simpl st k Hst1 end.
        ghcNormS.

        destruct (_ !! mtid) as [[? ?]|] eqn : Hmtid; ss; cycle 1.
        { ghcNormS.
          eapply gsim_Take_src with (X := False);
            [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss.
        }
        ghcNormS. case_decide; subst; cycle 1.
        { ghcNormS.
          eapply gsim_Take_src with (X := False);
            [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss.
        }
        rewrite /choose_index. ghcNormS.

        eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        unshelve eexists.
        { exists (mtid_helpee, stid_helpee). rewrite /= list_lookup_fmap Hthshelpee //. }
        rewrite list_insert_insert. ghcNormS.

        eapply gsim_SPut_src;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|exact Hst1|]; s.
        rewrite list_insert_insert. ghcNormS.
        eapply (map_Forall_insert_union_with _ _ SchI.v_tid) in Hst1 as Hsts; revert Hsts.
        repeat match goal with
        | H : map_Forall _ ?a |- context [base.insert ?k1 (Some ?v1) ?a] =>
          state_insert_simpl k1 v1 H
        end. intros Hsts.
        eapply gsim_tau_src; auto; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert. ghcNormS.

        eapply gsim_Yield_src; auto; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert. ghcNormS.

        eapply gsim_tau_src; auto.
        { rewrite list_lookup_insert_ne //=.
          rewrite list_lookup_fmap Hhelpee /=.
          rewrite /helpee_inprogress_s; hnorm_itr.
        }

        (* target proceed for helping *)
        ghcNormT. ghcNormS. rewrite option_Assume_sred.
        eapply gsim_option_Assume_both_view;
          [lookup_tac; do 2 f_equal
          |lookup_tac; do 2 f_equal
          |auto|eauto|].
        intros rt2 rs2 Hrs2 Hr2.
        rewrite !list_insert_insert. ghcNormT. ghcNormS.

        generalize arghelp.
        revert Hrs2 Hr2; generalize rt2 rs2; gcofix CIH2.
        clear dependent rt2 rs2.
        intros rt2 rs2 Hrs2 Hr2 arghelp2.
        rewrite unfold_iter. ghcNormT.
        eapply (gsim_Yield_tgt
          (HelpAuth (<[rid:=InProgress]> reqmap) ∗
           HelpRun (<[rid:=InProgress]> reqmap)) Nhelpee);
          [by apply wf_src|exact WF|exact Hsts|exact Hst2|exact Hrs2|exact Hr2
          |by lookup_tac; s; do 2 f_equal; hnorm_itr
          |by lookup_tac; s; do 2 f_equal; hnorm_itr
          | |].
        { (* direct job helping *)
          rewrite !list_insert_insert.

          rewrite {1}yield_namespace_unfold.
          eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          rewrite list_insert_insert.
          eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          exists None. rewrite list_insert_insert. ghcNormS. ghcNormT.

          zprogress with smj_bot smj_bot _ _.
          eapply gsim_jobs_both_view;
            try by rewrite ?length_insert ?length_fmap.
          intros rt3 rs3 [arg1|ret1] Hrs3 Hr3.
          { (* repeat *)
            eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
            eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
            rewrite !list_insert_insert.
            rewrite {1}unfold_iter. ghcNormS. ghcNormT.
            greplace_s; cycle 1.
            { gbase. eapply (CIH2 rt3 rs3 Hrs3 Hr3 arg1); eauto. }
            repeat f_equal; grind.
          }

          (* done - get back to the helper *)
          clear CIH2. ghcNormS. ghcNormT.

          rewrite {1}yield_namespace_unfold.
          eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          rewrite list_insert_insert. ghcNormS.
          eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          exists (Some true). ghcNormS.
          rewrite list_insert_insert option_Guarantee_sred.

          eapply gsim_option_Guarantee_both_view;
            [lookup_tac; s; do 2 f_equal
            |lookup_tac; s; do 2 f_equal
            |auto|eauto|].
          intros rt4 rs4 Hrs4 Hr4. simpl. rewrite ?list_insert_insert.
          ghcNormS; rewrite lookup_empty.
          eapply gsim_tau_src; auto; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          rewrite list_insert_insert.

          eapply gsim_Call_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|rewrite list_insert_insert].
          rewrite prog_s_yield; auto using wf_src.
          rewrite /yield /SchI.yield /cfunU /fbody_trivial. rewrite /= bind_ret_l -interpV_bind.
          eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|rewrite list_insert_insert].
          ghcNormS.
          eapply gsim_SGet_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|apply Hsts|]; s.
          rewrite !list_insert_insert.
          match goal with | |- context[?st !! ?k] => state_lookup_simpl st k Hsts end.
          eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          rewrite list_insert_insert.
          eapply gsim_GetTid_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          rewrite list_insert_insert.

          eapply gsim_SGet_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
          rewrite list_insert_insert.
          match goal with | |- context[?st !! ?k] => state_lookup_simpl st k Hst1 end. ghcNormS.

          rewrite Hthshelpee. ghcNormS. des_ifs_safe; ss. ghcNormS. rewrite /choose_index.
          eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          unshelve eexists.
          { exists (mtid, stid). rewrite list_lookup_fmap Hmtid //=. }
          rewrite list_insert_insert.

          eapply gsim_SPut_src; auto; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          rewrite list_insert_insert. ghcNormS.
          eapply (map_Forall_insert_union_with _ _ SchI.v_tid) in Hsts as Hsts2; revert Hsts2.
          repeat match goal with
          | H : map_Forall _ ?a |- context [base.insert ?k1 (Some ?v1) ?a] =>
            state_insert_simpl k1 v1 H
          end.
          intros Hsts2.
          eapply gsim_tau_src; auto; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          rewrite list_insert_insert.
          eapply gsim_Yield_src; auto; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          rewrite list_insert_insert. ghcNormS. rewrite list_insert_commute //.

          eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s. ghcNormS.
          ghcNormT. rewrite !option_Assume_sred.
          eapply gsim_option_Assume_both_view;
            [lookup_tac; do 2 f_equal
            |lookup_tac; do 2 f_equal
            |auto|eauto|].
          rewrite !list_insert_insert. intros rt5 rs5 Hrs5 Hr5.

          assert (Hip : (<[rid:=InProgress]> reqmap) !! rid = Some InProgress)
            by apply lookup_insert.
          pose proof (res_rel_publish (<[rid:=InProgress]> reqmap)
            rt5 rs5 rid ret1 Hip (conj Hrs5 Hr5))
            as [rt6 [Hrt6 [Hdone6 Hres6]]].
          rewrite insert_insert in Hres6.
          eapply gsim_Assume_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          exists rt6; splits; [exact Hrt6|exact Hdone6|].
          rewrite list_insert_insert. ghcNormT.

          rewrite {1}yield_namespace_unfold.
          eapply gsim_tau_src; auto; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
          rewrite list_insert_insert.

          eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          exists (None).
          rewrite list_insert_insert. ghcNormS.

          (* by coinduction *)
          zprogress. gbase. eapply (CIH rt6 rs5); eauto.
          set (i_helpee := ⇓cris (tau;; _)).
          eexists (<[stid := (⇓cris (ktr_s () ↑), ⇓cris (ktr_t () ↑), None)]>
            (<[stid_helpee := (i_helpee, _, Some (ThreadOwner phase_next
              (rid, Done ret1, (None, outgoing0))))]> tl)),
            _, _, _, _, (<[rid:=Done ret1]> reqmap).
          esplits; try match goal with | |- context[map_Forall _] => fail | |- _ => eauto end.
          { rewrite ?list_fmap_insert //=. }
          { rewrite ?list_fmap_insert //=.
            do 2 f_equal. rewrite list_insert_id //. rewrite list_lookup_fmap Hhelpee //.
          }
          { rewrite list_insert_commute //.
            eapply reqmap_rel_pend; eauto.
            { rewrite list_lookup_insert_ne //. }
            eapply reqmap_rel_id; eauto.
          }
          { intros i; destruct (decide (i = stid)).
            { subst; intros ??? Hin; rewrite list_lookup_insert in Hin; ss; clarify.
              rewrite length_insert //.
            }
            destruct (decide (i = stid_helpee)).
            { subst; intros ??? Hin; rewrite list_lookup_insert_ne // list_lookup_insert // in Hin.
              clarify; split.
              eapply Hdone_rel.
              subst i_helpee.
              rewrite /helpee_done_s. f_equal. grind.
              repeat (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
              eapply thread_role_wf_owner_done_nonprehelp. exact Hphase_next.
            }
            intros ??? Hin; rewrite ?list_lookup_insert_ne // in Hin; eapply Hlookup; eauto.
          }
        }

        (* freeze during job execution *)
        clear CIH2.
        intros Hmtid_helpee; split; [rewrite list_lookup_fmap Hmtid //|].
        intros mtidn_t stidn_t Hmtidn_t; exists mtidn_t, stidn_t; split; first done.
        intros rt3 rs3 Hrs3 Hr3.
        rewrite !list_insert_insert.
        assert (Hstn : map_Forall (const is_Some)
          ({[SchI.v_ths # ths↑; SchI.v_tid # mtidn_t↑]} +# st_ctx)).
        { eapply (map_Forall_insert_union_with _ _ SchI.v_tid) in Hsts as temp;
            revert temp.
          repeat match goal with
          | H : map_Forall _ ?a |- context [base.insert ?k1 (Some ?v1) ?a] =>
            state_insert_simpl k1 v1 Hsts
          end.
          i; eauto.
        }
        zprogress. gbase. eapply (CIH rt3 rs3); eauto; clear CIH.
        eexists (<[stid_helpee := (_, _, Some (ThreadOwner phase_next
          (rid, InProgress,
            (Some (rid, arghelp2, Nhelpee), outgoing0))))]>
          (<[stid := (_, _, Some (ThreadHelper
            (rid, (arghelp2, Nhelpee))))]> tl)),
          _, _, _, _, (<[rid:=InProgress]> reqmap);
          esplits; try refl.
        { rewrite !list_fmap_insert //=. }
        { rewrite !list_fmap_insert //=; f_equal.
          rewrite list_insert_commute //; f_equal.
          rewrite list_insert_id // list_lookup_fmap Hhelpee //=.
        }
        { rewrite list_insert_commute //. eapply reqmap_rel_pend_inprogress; eauto. }
        { rewrite list_insert_commute //.
          intros i; destruct (decide (i = stid)); subst; cycle 1.
          { intros ???; rewrite list_lookup_insert_ne //=.
            destruct (decide (i = stid_helpee)); subst.
            { rewrite list_lookup_insert //; intros ?; clarify; split.
              { eapply Hclaim_rel.
                rewrite /helpee_inprogress_s. f_equal.
                repeat (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
              }
              destruct phase_next; simpl.
              - apply list_lookup_fmap_Some in Hmtid_helpee as [[? ?] [? ?]]; eauto.
              - contradiction.
              - apply list_lookup_fmap_Some in Hmtid_helpee as [[? ?] [? ?]]; eauto.
            }
            intros Hlookup_i.
            rewrite list_lookup_insert_ne // in Hlookup_i.
            pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
            split; first exact Hrel_i.
            exact (thread_role_wf_switch stid stidn_t ths i no n Hwf_i).
          }
          intros ???; rewrite list_lookup_insert ?length_insert //=.
          intros ?%Some_inj; clarify; split; last done.
          eapply (help_rel_helper_inprogress arghelp2 Nhelper Nhelpee rid _ _ ktr_s); eauto.
          { f_equal. repeat (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind). }
          { rewrite /helper_inprogress_t. f_equal.
            repeat (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
          }
        }
        { exact Hstn. }
        { exact Hstn. }
        { exact (conj Hrs3 Hr3). }
      }
      { (* SchI.inner_spawn *)
        revert Htid; rewrite prog_s_inner_spawn; auto using wf_src; rewrite prog_t_inner_spawn //.
        rewrite /inner_spawn; ired; do 2 rewrite -interpV_bind; intros Htid.

        eapply gsim_tau_src; [rewrite list_lookup_fmap // Htid; s; do 2 f_equal; hnorm_itr|].
        eapply gsim_tau_tgt; [rewrite list_lookup_fmap // Htid; s; do 2 f_equal; hnorm_itr|].
        zprogress.

        rewrite /cfunU.
        destruct Any.downcast as [[]|]; s; ghcNormS; cycle 1.
        { eapply gsim_Take_src with (X := False);
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss.
        }
        eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          rewrite list_insert_insert.
        eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          rewrite list_insert_insert.
        rewrite !lookup_empty.

        ghcNormS; ghcNormT.
        case_bool_decide as Hs; ghcNormS;
          [|eapply gsim_Take_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss].

        eapply gsim_Call_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss.
          rewrite list_insert_insert.
        eapply gsim_Call_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss.
          rewrite list_insert_insert.
        hexploit (prog_s_prog_t s ctx rs rt); eauto;
          intros [[-> ->]|Hprog].
        { s; giter_s. ired. rewrite list_lookup_insert /=. gstep_s; done.
          rewrite length_fmap //.
        }
        zprogress.
        gbase.
        eapply (CIH rt rs); eauto.
        eexists (<[stid := (_, _, None)]> tl); ss; esplits; eauto.
        { rewrite list_fmap_insert //=. }
        { rewrite list_fmap_insert //=. }
        { eapply reqmap_rel_id; eauto. }
        { intros i1; destruct (decide (i1 = stid)); subst; cycle 1.
          { intros ???; rewrite list_lookup_insert_ne //=; apply Hlookup. }
          { rewrite list_lookup_insert; ii; clarify. split; ss.
            destruct Hprog as [Hprog|Hprog].
            { exfalso; des; subst s; apply Hs; set_solver+Hmsk. }
            destruct Hprog as [Hprog|Hprog].
            { eapply help_rel_call with (ctx:=ctx); eauto.
              { des; clarify; rewrite elem_of_union; right; done. }
              { i; ired; rewrite -?bind_tau -?SBRed.tau.
                eapply help_rel_inner_spawn; eauto.
                { rewrite /inner_spawn_pend; f_equal.
                  instantiate (1:=ret); grind.
                  repeat f_equal; extensionalities a; grind.
                }
                { rewrite /inner_spawn_pend.
	                  repeat f_equal; extensionalities a; grind.
	              }
	            }
	            }
	            destruct Hprog as [? [-> [msk1 [bd1 [-> ?]]]]]; s; unfold_trans; ired.
            rewrite -?interpV_bind.
            ides (bd1 t0↑).
            { rewrite ?SBRed.ret; ired. rewrite -?bind_tau -?SBRed.tau.
              eapply help_rel_inner_spawn; eauto.
              { rewrite /inner_spawn_pend. f_equal.
                f_equal; grind.
                repeat f_equal; extensionalities a; grind.
              }
              { rewrite /inner_spawn_pend. f_equal.
                f_equal; grind.
                repeat f_equal; extensionalities a; grind.
              }
            }
            { eapply help_rel_eq; eauto.
              i; s.
              rewrite -?bind_tau -?SBRed.tau.
              eapply help_rel_inner_spawn; eauto.
              { rewrite /inner_spawn_pend. f_equal.
                f_equal; grind.
                repeat f_equal; extensionalities a; grind.
              }
              { rewrite /inner_spawn_pend. f_equal.
                f_equal; grind.
                repeat f_equal; extensionalities a; grind.
              }
            }
            { eapply help_rel_eq; eauto.
              i; s.
              rewrite -?bind_tau -?SBRed.tau.
              eapply help_rel_inner_spawn; eauto.
              { rewrite /inner_spawn_pend. f_equal.
                f_equal; grind.
                repeat f_equal; extensionalities a; grind.
              }
              { rewrite /inner_spawn_pend. f_equal.
                f_equal; grind.
                repeat f_equal; extensionalities a; grind.
              }
            }
          }
        }
      }
      { (* SchI.spawn *)
        revert Htid; rewrite prog_s_spawn; auto using wf_src; rewrite prog_t_spawn //.
        rewrite /spawn; ired; do 2 rewrite -interpV_bind; intros Htid.

        eapply gsim_tau_src; [rewrite list_lookup_fmap // Htid; s; do 2 f_equal; hnorm_itr|].
        eapply gsim_tau_tgt; [rewrite list_lookup_fmap // Htid; s; do 2 f_equal; hnorm_itr|].
        zprogress.

        rewrite /cfunU /SchI.spawn.
        destruct Any.downcast as [[]|]; s; ghcNormS; cycle 1.
        { eapply gsim_Take_src with (X := False);
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss.
        }
        ghcNormT.

        eapply gsim_SGet_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
        rewrite list_insert_insert.
        match goal with | |- context[?st !! ?k] => state_lookup_simpl st k Hst1 end. ghcNormS.

        eapply gsim_SGet_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
        rewrite list_insert_insert.
        match goal with | |- context[?st !! ?k] => state_lookup_simpl st k Hst2 end. ghcNormT.

        eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        rewrite !list_insert_insert.
        destruct (decide (fn_name SchHdr._spawn ∈ msk)) as [Hspawnmsk|Hspawnmsk].
        { ghcNormS. case_bool_decide as a; des; first set_solver+a Hspawnmsk.
          s. eapply gsim_Take_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          done.
        }
        eapply gsim_Spawn_src.
        { lookup_tac; s; do 2 f_equal. etrans; first hnorm_itr.
          case_bool_decide as a; des; last (exfalso; apply a; split; ss).
          s. hnorm_itr.
        }
        eapply gsim_Spawn_tgt.
        { lookup_tac; s; do 2 f_equal. etrans; first hnorm_itr.
          case_bool_decide as a; des; last (exfalso; apply a; split; ss).
          s. hnorm_itr.
        }
        rewrite !list_insert_insert.
        rewrite prog_s_inner_spawn; auto using wf_src; rewrite prog_t_inner_spawn //=.
        ired.
        ghcNormS; ghcNormT.

        eapply gsim_SPut_src.
        { rewrite lookup_app list_lookup_insert // length_fmap //. }
        { exact Hst1. }
        rewrite insert_app_l // ?length_insert ?length_fmap // list_insert_insert.
        eapply map_Forall_insert_union_with in Hst1 as Hst1'; revert Hst1'.
        repeat match goal with
        | H : map_Forall _ ?a |- context [base.insert ?k1 (Some ?v1) ?a] =>
          state_insert_simpl k1 v1 H
        end.
        intros Hst1'.
        ghcNormS.

        eapply gsim_SPut_tgt.
        { rewrite lookup_app list_lookup_insert // length_fmap //. }
        { exact Hst2. }
        rewrite insert_app_l // ?length_insert ?length_fmap // list_insert_insert.
        pose proof Hst1' as Hst2'.
        ghcNormT.

        zprogress. gbase.
        eapply (CIH rt rs); eauto.
        eexists ((<[stid := (_, _, None)]> tl) ++
          [(inner_spawn (s, t0)↑, inner_spawn (s, t0)↑, None)]); ss.
        esplits; eauto.
        { assert (Hvths : is_Some
              (({[SchI.v_ths # ths↑; SchI.v_tid # mtid↑]}
                : gmap key (option Any.t)) !! SchI.v_ths)).
          { rewrite lookup_insert; eauto. }
          rewrite (insert_union_with_l' _ _ _ _ Hst1 Hvths) insert_insert //. }
        { rewrite ?fmap_app list_fmap_insert //=. }
        { rewrite ?fmap_app list_fmap_insert //=. }
        { eapply reqmap_rel_append; eauto.
          eapply reqmap_rel_id; eauto.
        }
        { intros i1; destruct (decide (i1 = length tl)); subst.
          { intros ???; rewrite lookup_app_r // ?length_insert; try lia.
            rewrite Nat.sub_diag /=; intros Heq; inv Heq.
            split; ss.
            eapply (help_rel_call _ _ (λ a, Ret a) (λ a, Ret a)
              ctx rs rt SchHdr._spawn.1); eauto.
            { rewrite /HelpingOn.t /SchI.t; ss; set_solver-. }
            { rewrite prog_s_inner_spawn; auto using wf_src; s; ired;
                rewrite -!interpV_bind. grind. }
            { rewrite prog_t_inner_spawn; auto; s; ired; rewrite -!interpV_bind. grind. }
            i; rewrite !interpV_ret; eapply help_rel_ret; eauto.
          }
          destruct (decide (i1 = stid)); subst.
          { intros ???; rewrite -insert_app_l // list_lookup_insert // ?length_app; try lia.
            intros EQ; clarify.
          }
          rewrite -insert_app_l // list_lookup_insert_ne //.
          intros ??? [[Hilen Hi]|[??]]%lookup_snoc_Some; last clarify.
          eapply Hlookup in Hi; des; split; eauto.
          eapply thread_role_wf_app; eauto.
        }
        { assert (Hvths : is_Some
              (({[SchI.v_ths # ths↑; SchI.v_tid # mtid↑]}
                : gmap key (option Any.t)) !! SchI.v_ths)).
          { rewrite lookup_insert; eauto. }
          rewrite (insert_union_with_l' _ _ _ _ Hst1 Hvths) insert_insert.
          exact Hst1'.
        }
      }
      { (* SchI.yield *)
        revert Htid; rewrite prog_s_yield; auto using wf_src; rewrite prog_t_yield //.
        rewrite /yield; ired; do 2 rewrite -interpV_bind; intros Htid.

        eapply gsim_tau_src; [rewrite list_lookup_fmap // Htid; s; do 2 f_equal; hnorm_itr|].
        eapply gsim_tau_tgt; [rewrite list_lookup_fmap // Htid; s; do 2 f_equal; hnorm_itr|].
        zprogress.

        rewrite /cfunU /SchI.yield /SchI.choose_index.
        destruct Any.downcast as [[]|]; s; ghcNormS; cycle 1.
        { eapply gsim_Take_src with (X := False);
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss.
        }
        ghcNormT.

        eapply gsim_SGet_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
        rewrite list_insert_insert.
        match goal with | |- context[?st !! ?k] => state_lookup_simpl st k Hst1 end. ghcNormS.

        eapply gsim_SGet_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
        rewrite list_insert_insert.
        match goal with | |- context[?st !! ?k] => state_lookup_simpl st k Hst2 end. ghcNormT.

        eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        rewrite !list_insert_insert.

        eapply gsim_GetTid_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert.
        eapply gsim_GetTid_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert.

        eapply gsim_SGet_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
        rewrite list_insert_insert.
        match goal with | |- context[?st !! ?k] => state_lookup_simpl st k Hst1 end. ghcNormS.

        eapply gsim_SGet_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
        rewrite list_insert_insert.
        match goal with | |- context[?st !! ?k] => state_lookup_simpl st k Hst2 end. ghcNormT.

        destruct (_ !! mtid) as [[? ?]|]; ghcNormS; ghcNormT; cycle 1.
        { eapply gsim_Take_src with (X := False);
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss.
        }
        case_decide; ghcNormS; ghcNormT; subst; cycle 1.
        { eapply gsim_Take_src with (X := False);
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss.
        }

        eapply gsim_Choose_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        intros [[mtid_t1 stid_t1] Hmtid_t1]; rewrite list_insert_insert. ghcNormT; ss.
        eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        exists (exist _ (mtid_t1, stid_t1) Hmtid_t1); rewrite list_insert_insert. ghcNormS; ss.

        eapply gsim_SPut_src; auto; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert. ghcNormS.
        eapply map_Forall_insert_union_with with (k:=SchI.v_tid) in Hst1 as Hst1'; revert Hst1'.
        repeat match goal with
        | H : map_Forall _ ?a |- context [base.insert ?k1 (Some ?v1) ?a] =>
          state_insert_simpl k1 v1 H
        end.
        intros Hst1'.

        eapply gsim_SPut_tgt;
          [lookup_tac; s; do 2 f_equal; hnorm_itr|exact Hst2|]; s.
        rewrite list_insert_insert. ghcNormT.
        pose proof Hst1' as Hst2'.

        eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        rewrite !list_insert_insert.

        eapply gsim_Yield_src; auto; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert. ghcNormS.
        eapply GSimAux.gsim_Yield_tgt; auto; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
        rewrite list_insert_insert. ghcNormT. ired.

        zprogress. gbase. eapply (CIH rt rs); eauto.
        eexists (<[stid := (_, _, None)]> tl); esplits; eauto.
          { assert (Hvtid : is_Some
              (({[SchI.v_ths # ths↑; SchI.v_tid # mtid↑]}
                : gmap key (option Any.t)) !! SchI.v_tid)).
          { rewrite lookup_insert_ne ?lookup_insert //; ii; clarify. }
          rewrite (insert_union_with_l' _ _ _ _ Hst1 Hvtid).
          rewrite insert_commute; [rewrite insert_insert //|ii; clarify]. }
        { rewrite list_fmap_insert //=. }
        { rewrite list_fmap_insert //=. }
        { eapply reqmap_rel_id; eauto. }
        { intros i; destruct (decide (i = stid)); subst; cycle 1.
          { intros ??? Hlookup_i.
            rewrite list_lookup_insert_ne //= in Hlookup_i.
            pose proof (Hlookup _ _ _ _ Hlookup_i) as [Hrel_i Hwf_i].
            split; first exact Hrel_i.
            exact (thread_role_wf_switch stid stid_t1 ths i no n Hwf_i).
          }
          { rewrite list_lookup_insert; ii; clarify. }
        }
        { assert (Hvtid : is_Some
              (({[SchI.v_ths # ths↑; SchI.v_tid # mtid↑]}
                : gmap key (option Any.t)) !! SchI.v_tid)).
          { rewrite lookup_insert_ne ?lookup_insert //; ii; clarify. }
          rewrite (insert_union_with_l' _ _ _ _ Hst1 Hvtid).
          rewrite insert_commute; [rewrite insert_insert; exact Hst1'|ii; clarify].
        }
      }
      { (* SchI.join *)
        revert Htid; rewrite prog_s_join; auto using wf_src; rewrite prog_t_join //.
        rewrite /join; ired; do 2 rewrite -interpV_bind; intros Htid.

        eapply gsim_tau_src; [rewrite list_lookup_fmap // Htid; s; do 2 f_equal; hnorm_itr|].
        eapply gsim_tau_tgt; [rewrite list_lookup_fmap // Htid; s; do 2 f_equal; hnorm_itr|].
        zprogress.

        rewrite /cfunU /SchI.join.
        destruct Any.downcast as [n|]; s; ghcNormS; cycle 1.
        { eapply gsim_Take_src with (X := False);
          [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss.
        }
        ghcNormT.

        rewrite unfold_iterC; ired.
        eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        rewrite !list_insert_insert.

        eapply gsim_SGet_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
        rewrite list_insert_insert.
        match goal with | |- context[?st !! ?k] => state_lookup_simpl st k Hst1 end. ghcNormS.

        eapply gsim_SGet_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
        rewrite list_insert_insert.
        match goal with | |- context[?st !! ?k] => state_lookup_simpl st k Hst2 end. ghcNormT.

        destruct (ths !! n) as [[? [rv|]]|] eqn : Hret; rewrite Hret /=; ghcNormS; ghcNormT.
        { (* Join-return *)
          zprogress; gbase. eapply (CIH rt rs); eauto.
          eexists (<[stid := (_, _, None)]> tl); esplits; eauto.
          { rewrite list_fmap_insert //=. }
          { rewrite list_fmap_insert //=. }
          { eapply reqmap_rel_id; eauto. }
          { intros i; destruct (decide (i = stid)); subst; cycle 1.
            { intros ???; rewrite list_lookup_insert_ne //=; apply Hlookup. }
            { rewrite list_lookup_insert; ii; clarify. }
          }
        }
        { (* Join-loop *)
          rewrite /ccallU !lookup_empty.
          eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          rewrite !list_insert_insert.

          ghcNormS. ghcNormT.
          destruct (decide (fn_name SchHdr.yield ∈ msk)) as [Hspawnmsk|Hspawnmsk].
          { ghcNormS. case_bool_decide as a; des; first set_solver+a Hspawnmsk.
            s. eapply gsim_Take_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
            done.
          }
          eapply gsim_Call_src.
          { lookup_tac; s; do 2 f_equal. etrans; first hnorm_itr.
            case_bool_decide as a; des; last (exfalso; apply a; split; ss).
            s. hnorm_itr.
          }
          eapply gsim_Call_tgt.
          { lookup_tac; s; do 2 f_equal. etrans; first hnorm_itr.
            case_bool_decide as a; des; last (exfalso; apply a; split; ss).
            s. hnorm_itr.
          }
          rewrite !list_insert_insert. ghcNormT.

          zprogress.
          gbase. eapply (CIH rt rs); eauto.
          eexists (<[stid := (_, _, None)]> tl); esplits; eauto.
          { rewrite list_fmap_insert //=. }
          { rewrite list_fmap_insert //=. }
          { eapply reqmap_rel_id; eauto. }
          { intros i1; destruct (decide (i1 = stid)); subst; cycle 1.
            { intros ???; rewrite list_lookup_insert_ne //=; apply Hlookup. }
            { rewrite list_lookup_insert; ii; clarify.
              split; ss. eapply (help_rel_call _ _ _ _ ctx rs rt
                (SchHdr.yield.1)); eauto.
              { set_solver-. }
              intros ret; ss.
              eapply (help_rel_join _ _ ret _ _ n); eauto.
              { rewrite /join_pend /ccallU. f_equal.
                do 3 (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
                repeat f_equal; extensionalities a; destruct a; grind.
                repeat f_equal; extensionalities a; grind.
              }
              { rewrite /join_pend /ccallU. f_equal.
                do 3 (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
              }
            }
          }
        }

        (* join-None *)
        zprogress.
        gbase. eapply (CIH rt rs); eauto.
        eexists (<[stid := (_, _, None)]> tl); esplits; eauto.
        { rewrite list_fmap_insert //=. }
        { rewrite list_fmap_insert //=. }
        { eapply reqmap_rel_id; eauto. }
        { intros i; destruct (decide (i = stid)); subst; cycle 1.
          { intros ???; rewrite list_lookup_insert_ne //=; apply Hlookup. }
          { rewrite list_lookup_insert; ii; clarify. }
        }
      }
    }
    { (* inner spawn - continuation *)
      rewrite /inner_spawn_pend in Htid.
      eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].

      destruct Any.downcast as [n|]; s; ghcNormS; cycle 1.
      { eapply gsim_Take_src with (X := False);
        [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss.
      }
      ghcNormT.

      eapply gsim_SGet_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
      rewrite list_insert_insert.
      match goal with | |- context[?st !! ?k] => state_lookup_simpl st k Hst1 end. ghcNormS.

      eapply gsim_SGet_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
      rewrite list_insert_insert.
      match goal with | |- context[?st !! ?k] => state_lookup_simpl st k Hst1 end. ghcNormS.

      eapply gsim_SGet_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
      rewrite list_insert_insert.
      match goal with | |- context[?st !! ?k] => state_lookup_simpl st k Hst2 end. ghcNormT.

      eapply gsim_SGet_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
      rewrite list_insert_insert.
      match goal with | |- context[?st !! ?k] => state_lookup_simpl st k Hst2 end. ghcNormT.

      destruct (ths !! mtid) as [[? ?]|] eqn : Hmtid;
        rewrite Hmtid; ghcNormS; ghcNormT; cycle 1.
      { eapply gsim_Take_src with (X := False);
        [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss.
      }

      eapply gsim_SPut_src; auto; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
      rewrite list_insert_insert. ghcNormS.
      eapply map_Forall_insert_union_with in Hst1 as Hst1'; revert Hst1'.
      repeat match goal with
      | H : map_Forall _ ?a |- context [base.insert ?k1 (Some ?v1) ?a] =>
        state_insert_simpl k1 v1 H
      end.
      intros Hst1'.

      eapply gsim_SPut_tgt;
        [lookup_tac; s; do 2 f_equal; hnorm_itr|exact Hst2|]; s.
      rewrite list_insert_insert. ghcNormT.
      pose proof Hst1' as Hst2'.

      zprogress. gbase. eapply (CIH rt rs); eauto.
      eexists (<[stid := (_, _, None)]> tl); esplits; eauto.
      { assert (Hvths : is_Some
            (({[SchI.v_ths # ths↑; SchI.v_tid # mtid↑]}
              : gmap key (option Any.t)) !! SchI.v_ths)).
        { rewrite lookup_insert; eauto. }
        rewrite (insert_union_with_l' _ _ _ _ Hst1 Hvths) insert_insert //. }
      { rewrite list_fmap_insert //=. }
      { rewrite list_fmap_insert //=. }
      { eapply reqmap_rel_id; eauto. }
      { intros stid2; destruct (decide (stid2 = stid)); subst; cycle 1.
        { intros itr_s2 itr_t2 no2; rewrite list_lookup_insert_ne //=.
          intros Hi; pose proof Hi as Hi'; revert Hi'; intros [Hi1 Hi2]%Hlookup; split; eauto.
          exact (thread_role_wf_update_result stid ths stid2 no2
            mtid n0 o (Some n) Hmtid Hi2).
        }
        { rewrite list_lookup_insert; ii; clarify. split; ss.
          eapply help_rel_terminate; eauto.
          { f_equal; symmetry; hnorm_itr. }
          { f_equal; etrans; first hnorm_itr; symmetry; hnorm_itr. }
        }
      }
      { assert (Hvths : is_Some
            (({[SchI.v_ths # ths↑; SchI.v_tid # mtid↑]}
              : gmap key (option Any.t)) !! SchI.v_ths)).
        { rewrite lookup_insert; eauto. }
        rewrite (insert_union_with_l' _ _ _ _ Hst1 Hvths) insert_insert.
        exact Hst1'.
      }
    }
    { (* join - continuation *)
      rewrite /join_pend in Htid.
      eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].

      destruct Any.downcast as [n|]; s; ghcNormS; cycle 1.
      { eapply gsim_Take_src with (X := False);
        [lookup_tac; s; do 2 f_equal; hnorm_itr|]; ss.
      }
      ghcNormT.

      rewrite unfold_iterC; ired.
      eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      rewrite !list_insert_insert.

      eapply gsim_SGet_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
      rewrite list_insert_insert.
      match goal with | |- context[?st !! ?k] => state_lookup_simpl st k Hst1 end. ghcNormS.

      eapply gsim_SGet_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|auto|]; s.
      rewrite list_insert_insert.
      match goal with | |- context[?st !! ?k] => state_lookup_simpl st k Hst2 end. ghcNormT.

      destruct (ths !! tid) as [[? [rv|]]|] eqn : Hret; rewrite Hret /=.
      { (* Join-return *)
        ghcNormS; ghcNormT.
        zprogress. gbase. eapply (CIH rt rs); eauto.
        eexists (<[stid := (_, _, None)]> tl); esplits; eauto.
        { rewrite list_fmap_insert //=. }
        { rewrite list_fmap_insert //=. }
        { eapply reqmap_rel_id; eauto. }
        { intros i; destruct (decide (i = stid)); subst; cycle 1.
          { intros ???; rewrite list_lookup_insert_ne //=; apply Hlookup. }
          { rewrite list_lookup_insert; ii; clarify. }
        }
      }
      { (* Join-loop *)
        rewrite /ccallU. ghcNormS; ghcNormT.
        rewrite !lookup_empty.
        eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        rewrite !list_insert_insert.

        ghcNormS; ghcNormT.
        destruct (decide (fn_name SchHdr.yield ∈ msk)) as [Hspawnmsk|Hspawnmsk].
        { ghcNormS. case_bool_decide as a; des; first set_solver+a Hspawnmsk.
          s. eapply gsim_Take_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
          done.
        }
        eapply gsim_Call_src.
        { lookup_tac; s; do 2 f_equal. etrans; first hnorm_itr.
          case_bool_decide as a; des; last (exfalso; apply a; split; ss).
          s. hnorm_itr.
        }
        eapply gsim_Call_tgt.
        { lookup_tac; s; do 2 f_equal. etrans; first hnorm_itr.
          case_bool_decide as a; des; last (exfalso; apply a; split; ss).
          s. hnorm_itr.
        }
        rewrite !list_insert_insert. ghcNormS. ghcNormT.

        zprogress. gbase. eapply (CIH rt rs); eauto.
        eexists (<[stid := (_, _, None)]> tl); esplits; eauto.
        { rewrite list_fmap_insert //=. }
        { rewrite list_fmap_insert //=. }
        { eapply reqmap_rel_id; eauto. }
        { intros i1; destruct (decide (i1 = stid)); subst; cycle 1.
          { intros ???; rewrite list_lookup_insert_ne //=; apply Hlookup. }
          { rewrite list_lookup_insert; ii; clarify.
            split; ss. eapply (help_rel_call _ _ _ _ ctx rs rt
              (SchHdr.yield.1)); eauto.
            { set_solver-. }
            intros ret; ss; eapply (help_rel_join _ _ ret _ _ tid); eauto.
            { rewrite /join_pend /ccallU. f_equal.
              do 3 (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
              repeat f_equal; extensionalities a; destruct a; grind.
              repeat f_equal; extensionalities a; grind.
            }
            { rewrite /join_pend /ccallU. f_equal.
              do 3 (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
              repeat f_equal; extensionalities a; destruct a; grind.
              repeat f_equal; extensionalities a; grind.
            }
          }
        }
      }

      (* join-None *)
      ghcNormS; ghcNormT.
      zprogress. gbase. eapply (CIH rt rs); eauto.
      eexists (<[stid := (_, _, None)]> tl); esplits; eauto.
      { rewrite list_fmap_insert //=. }
      { rewrite list_fmap_insert //=. }
      { eapply reqmap_rel_id; eauto. }
      { intros i; destruct (decide (i = stid)); subst; cycle 1.
        { intros ???; rewrite list_lookup_insert_ne //=; apply Hlookup. }
        { rewrite list_lookup_insert; ii; clarify. }
      }
    }
    { (* inner_spawn - continuation *)
      revert Htid; rewrite /Sch.terminate; unseal SCH; rewrite unfold_iterC; intros Htid.
      eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].

      ghcNormS; ghcNormT.
      rewrite !lookup_empty.
      eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      rewrite !list_insert_insert.

      ghcNormS; ghcNormT.
      destruct (decide (fn_name SchHdr.yield ∈ msk)) as [Hspawnmsk|Hspawnmsk].
      { ghcNormS. case_bool_decide as a; des; first set_solver+a Hspawnmsk.
        s. eapply gsim_Take_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
        done.
      }
      eapply gsim_Call_src.
      { lookup_tac; s; do 2 f_equal. etrans; first hnorm_itr.
        case_bool_decide as a; des; last (exfalso; apply a; split; ss).
        s. hnorm_itr.
      }
      eapply gsim_Call_tgt.
      { lookup_tac; s; do 2 f_equal. etrans; first hnorm_itr.
        case_bool_decide as a; des; last (exfalso; apply a; split; ss).
        s. hnorm_itr.
      }
      ghcNormS. ghcNormT. rewrite !list_insert_insert.

      zprogress. gbase. eapply (CIH rt rs); eauto.
      eexists (<[stid := (_, _, None)]> tl); esplits; eauto.
      { rewrite list_fmap_insert //=. }
      { rewrite list_fmap_insert //=. }
      { eapply reqmap_rel_id; eauto. }
      { intros i1; destruct (decide (i1 = stid)); subst; cycle 1.
        { intros ???; rewrite list_lookup_insert_ne //=; apply Hlookup. }
        { rewrite list_lookup_insert; ii; clarify.
          split; last ss.
          eapply (help_rel_call _ _ _ _ ctx rs rt (SchHdr.yield.1));
            eauto.
          { set_solver-. }
          i; s.
          eapply help_rel_eq with (itr := tau;; Ret ()↑).
          { f_equal. symmetry. etrans; first hnorm_itr. do 2 f_equal.
            lazymatch goal with
            | |- _ = ?rhs => instantiate (1 := λ _, rhs)
            end.
            etrans; first hnorm_itr; symmetry; hnorm_itr.
          }
          { f_equal. symmetry. etrans; first hnorm_itr. do 2 f_equal.
            lazymatch goal with
            | |- _ = ?rhs => instantiate (1 := λ _, rhs)
            end.
            etrans; first hnorm_itr; symmetry; hnorm_itr.
          }
          { instantiate (1:=msk_scp [] msk_true); split; ii; ss. }
          { ii; clarify. }
          i; ss.
          eapply help_rel_terminate; eauto; rewrite /Sch.terminate; unseal SCH.
          { f_equal; etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr.
            repeat f_equal; extensionalities a; destruct a; grind.
          }
          { f_equal; etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr.
            repeat f_equal; extensionalities a; destruct a; grind.
          }
        }
      }
    }
  Qed.
End HelpingOnOffOrdinary.
