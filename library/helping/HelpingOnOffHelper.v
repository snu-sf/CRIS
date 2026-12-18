From CRIS.common Require Import CRIS.
From CRIS.modules Require Import LMod SMod.
From CRIS.simulations.gsim Require Import
  GSim GSimAdequacy GSimTactics GSimAux GSimMod.
From CRIS.filter Require Import CallFilter.
From CRIS.scheduler Require Import SchHeader SchI SchA.
From CRIS.helping Require Export HelpingOnOffBase.
From CRIS.helping Require Import HelpingOnOffAux HelpingOnOffResource.

Section HelpingOnOffHelper.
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
  Local Notation yield := (yield msk).
  Local Notation prog_s_yield := (prog_s_yield mn msk jobs).
  Local Notation helpee_inprogress_s :=
    (helpee_inprogress_s mn jobs).
  Local Notation helper_inprogress_t :=
    (helper_inprogress_t mn jobs).
  Local Notation helpee_done_s := (helpee_done_s mn).
  Local Notation help_rel_helpee_incoming_steps :=
    (help_rel_helpee_incoming_steps mn msk jobs).
  Local Notation help_rel_helper_inprogress :=
    (help_rel_helper_inprogress mn msk jobs).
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

  Lemma helping_sim_helper
      (rt rs : Σ) (f_t f_s : smj)
      (tl : list
        (itree (lmodE Σ) Any.t * itree (lmodE Σ) Any.t *
          option thread_role))
      (mtid stid : nat) (ths : list (nat * option SAny.t))
      (st_ctx : gmap key (option Any.t)) (reqmap : gmap nat help_state)
      (Hreqmap : reqmap_rel tl reqmap)
      (Hlookup :
        ∀ i itr_s itr_t no, tl !! i = Some (itr_s, itr_t, no) →
          help_rel mn msk jobs itr_s itr_t no ∧
          thread_role_wf stid ths i no)
      (Hst1 Hst2 : map_Forall (const is_Some)
        ({[SchI.v_ths # ths↑; SchI.v_tid # mtid↑]} +# st_ctx))
      (Hres : res_rel reqmap rt rs)
      (Hrs : ✓ rs)
      (Hr : Own rs ⊢ |==> Own rt ∗ HelpAuth reqmap ∗ HelpRun reqmap)
      (itr_src itr_tgt : itree (lmodE Σ) Any.t)
      (helper : nat * (SAny.t * option namespace))
      (Htid :
        tl !! stid =
          Some (itr_src, itr_tgt, Some (ThreadHelper helper))) :
    helping_sim_goal mn msk jobs ctx r rt rs
      ({[SchI.v_ths # ths↑; SchI.v_tid # mtid↑]} +# st_ctx)
      ({[SchI.v_ths # ths↑; SchI.v_tid # mtid↑]} +# st_ctx)
      (stid, (fst ∘ fst <$> tl))
      (stid, (snd ∘ fst <$> tl)) f_t f_s.
  Proof.
    destruct helper as [rid [arg N_helpee]].
    { (* 4. InProgress helper thread *)
      eapply Hlookup in Htid as Htid'; destruct Htid' as [Hrel Hex].
      eapply lookup_lt_Some in Htid as Htidlen.
      inv Hrel; ss.

      eapply gsim_tau_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      eapply gsim_tau_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].

      pose proof Hreqmap as Hreqmap';
        destruct Hreqmap' as [Hnodup [[f [Hf1 [Hf2 Hf3]]] [Hrel1 Hrel2]]].
      destruct (Hf2 stid) as [_ Hhelper].
      destruct Hhelper as [stid2 Hfstid2].
      { rewrite /helper_at list_lookup_fmap Htid; ss; eauto. }
      hexploit (Hf3 stid stid2 rid (arg, N_helpee)); eauto.
      { rewrite /helper_at list_lookup_fmap Htid //. }
      intros [outgoing Howner].
      destruct (owner_at_Some_inv _ _ _ Howner) as
        [[itr2_s itr2_t] [phase_helpee Hstid2]].
      hexploit (Hlookup stid2 _ _ _ Hstid2); intros [Hstid2rel Hstid2wf].
      assert (Hstid_ne : stid2 ≠ stid).
      { intros ->. rewrite Htid in Hstid2. discriminate. }
      pose proof (help_rel_helpee_incoming_steps phase_helpee N_helpee
        rid arg outgoing itr2_s itr2_t Hstid2rel) as Hincoming.
      destruct Hincoming as
        [outgoing0 phase_next k_helpee Hphase_next
          Hsource Hclaim_rel Hdone_rel
        |k_helpee Hsource|].
      2: simpl in Hstid2wf; destruct Hstid2wf as [Heq _];
        exfalso; apply Hstid_ne; exact Heq.
      2: simpl in Hstid2wf; destruct Hstid2wf as [Heq _];
        exfalso; apply Hstid_ne; exact Heq.
      subst itr2_s.
      assert (Hstid2scheduled :
        ∃ mtid2 ro2, ths !! mtid2 = Some (stid2, ro2)).
      { destruct phase_next; simpl in Hstid2wf.
        - exact Hstid2wf.
        - destruct Hstid2wf as [-> _]. contradiction.
        - exact Hstid2wf.
      }
      destruct Hstid2scheduled as [mtid2 [ro2 Hstid2ths]].
      eapply lookup_lt_Some in Hstid2 as Hstid2len.

      eapply gsim_option_Assume_Guarantee_src; [lookup_tac; do 2 f_equal|].
      { repeat (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind). }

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
      ghcNormS.

      rewrite /choose_index.
      eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      unshelve eexists.
      { exists (mtid2, stid2). rewrite /= list_lookup_fmap Hstid2ths //. }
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
      { rewrite !list_lookup_insert_ne //=.
        { rewrite list_lookup_fmap Hstid2 //=. }
      }

      (* target proceed for helping *)
      ghcNormT. ghcNormS.
      eapply gsim_option_Assume_both_view;
        [lookup_tac; do 2 f_equal
        |lookup_tac; do 2 f_equal
        |auto|eauto|].
      intros rt1 rs1 Hrs1 Hr1.
      rewrite !list_insert_insert. ghcNormT. ghcNormS.

      generalize arg.
      revert Hrs1 Hr1; generalize rt1 rs1; gcofix CIH2.
      clear dependent rt1 rs1.
      intros rt1 rs1 Hrs1 Hr1 arg2.
      eapply (gsim_Yield_tgt (HelpAuth reqmap ∗ HelpRun reqmap) N_helpee);
        [by apply wf_src|exact WF|exact Hsts|exact Hst2|exact Hrs1|exact Hr1
        |by lookup_tac; s; do 2 f_equal; hnorm_itr
        |by lookup_tac; s; do 2 f_equal; hnorm_itr
        | |]; cycle 1.
      { (* freeze during job execution *)
        clear CIH2.
        intros Hmtid_helpee; split; [rewrite list_lookup_fmap Hmtid //|].
        intros mtidn_t stidn_t Hmtidn_t; exists mtidn_t, stidn_t; split; first done.
        intros rt2 rs2 Hrs2 Hr2.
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
        zprogress. gbase. eapply (CIH rt2 rs2); eauto; clear CIH.
        eexists (<[stid2 := (_, _, Some (ThreadOwner phase_next
          (rid, InProgress, (Some (rid, arg2, N_helpee), outgoing0))))]>
          (<[stid := (_, _, Some (ThreadHelper (rid, (arg2, N_helpee))))]> tl)),
          _, _, _, _, reqmap;
          esplits; try refl.
        { rewrite !list_fmap_insert //=. }
        { rewrite !list_fmap_insert //=; f_equal.
          rewrite list_insert_commute //; f_equal.
          rewrite list_insert_id // list_lookup_fmap Hstid2 //=.
        }
        { rewrite list_insert_commute //.
          rewrite -(insert_id reqmap rid InProgress).
          { eapply reqmap_rel_id_2; eauto.
            - rewrite list_lookup_fmap Htid //=.
            - rewrite list_lookup_fmap Hstid2 //=.
          }
          eapply (Hrel1 stid2); exact Howner.
        }
        { rewrite list_insert_commute //.
          intros i; destruct (decide (i = stid)); subst; cycle 1.
          { intros ???; rewrite list_lookup_insert_ne //=.
            destruct (decide (i = stid2)); subst.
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
          eapply (help_rel_helper_inprogress arg2 N_helper N_helpee _ _ _ ktr_s); eauto.
          { f_equal. rewrite SRed.bind option_Assume_sred.
            repeat (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
          }
          { rewrite /helper_inprogress_t. f_equal.
            repeat (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
          }
        }
        { exact Hstn. }
        { exact Hstn. }
        { exact (conj Hrs2 Hr2). }
      }

      (* direct job helping *)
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
      intros rt3 rs3 Hrs3 Hr3.
      simpl. rewrite ?list_insert_insert.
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

      rewrite Hstid2ths. ghcNormS. des_ifs_safe; ss. ghcNormS. rewrite /choose_index.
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
      rewrite !list_insert_insert. intros rt4 rs4 Hrs4 Hr4.

      assert (Hip : reqmap !! rid = Some InProgress).
      { eapply (Hrel1 stid2); exact Howner. }
      pose proof (res_rel_publish reqmap rt4 rs4 rid ret1 Hip
        (conj Hrs4 Hr4)) as [rt5 [Hrt5 [Hupd5 Hres5]]].
      eapply gsim_Assume_tgt; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      exists rt5; splits; [done|exact Hupd5|].
      rewrite list_insert_insert. ghcNormT.

      rewrite {1}yield_namespace_unfold.
      eapply gsim_tau_src; auto; [lookup_tac; s; do 2 f_equal; hnorm_itr|]; s.
      rewrite list_insert_insert.
      eapply gsim_Choose_src; [lookup_tac; s; do 2 f_equal; hnorm_itr|].
      exists (None).
      rewrite list_insert_insert. ghcNormS.

      (* by coinduction *)
      zprogress. gbase. eapply (CIH rt5 rs4); eauto.
      set (i_helpee := ⇓cris (tau;; _)).
      eexists (<[stid := (⇓cris (ktr_s () ↑), ⇓cris (ktr_t () ↑), None)]>
        (<[stid2 := (i_helpee, _, Some (ThreadOwner phase_next
          (rid, Done ret1, (None, outgoing0))))]> tl)),
        mtid, stid, ths, st_ctx, (<[rid:=Done ret1]> reqmap).
      esplits; try match goal with | |- context[map_Forall _] => fail | |- _ => eauto end.
      { rewrite ?list_fmap_insert //=. }
      { rewrite ?list_fmap_insert //=.
        do 2 f_equal. rewrite list_insert_id //. rewrite list_lookup_fmap Hstid2 //.
      }
      { eapply reqmap_rel_inprogress_done; eauto.
        { rewrite list_lookup_fmap Htid //. }
        { rewrite list_lookup_fmap Hstid2 //. }
      }
      { intros i; destruct (decide (i = stid)).
        { subst; intros ??? Hin; rewrite list_lookup_insert in Hin; ss; clarify.
          rewrite length_insert //.
        }
        rewrite list_lookup_insert_ne //.
        destruct (decide (i = stid2)).
        { subst; intros ??? Hin; rewrite // list_lookup_insert // in Hin.
          clarify; split; last
            (eapply thread_role_wf_owner_done_nonprehelp; exact Hphase_next).
          eapply Hdone_rel.
          subst i_helpee.
          rewrite /helpee_done_s. f_equal. grind.
          repeat (etrans; first hnorm_itr; symmetry; etrans; first hnorm_itr; grind).
        }
        intros ??? Hin; rewrite ?list_lookup_insert_ne // in Hin; eapply Hlookup; eauto.
      }
    }
  Qed.
End HelpingOnOffHelper.
