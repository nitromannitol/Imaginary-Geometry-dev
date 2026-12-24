import IGBlueprint.Lib.N11_4SrgCom

/-! # Node 11.4, the order for the gate `0`: the wall on the line of the chart

`wall_order`: beyond the last point where the path touches the wall, the wall is seen in order on its own side of the line, up to the goal, and before that no point of
the wall off the path is seen. The state is the plane situation `N11_4Sqq.Sit`, compared with the chart of the lane by `N11_4Srg.Cmp`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sre
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sqq IGBlueprint.Lib.N11_4Srg
open IGBlueprint.Lib.N7_3Fin (realPt_mem)
open IGBlueprint.Lib.N11_4Sqn (real_cont)

variable {t : Side} {f φ : SphereMap} {V R : Region} {W X P : Set Sph}

theorem ray_inf (t : Side) {T : Set Sph} {r₀ : ℝ} (hT : ∀ r, r₀ < r → realPt (t.sign * r) ∈ T) :
    ∃ v : ℕ → ℝ, (∀ n, r₀ < v n) ∧ (∀ n : ℕ, v 0 ≤ v n) ∧ Tendsto (fun n => realPt (t.sign * v n)) atTop (𝓝[T] pole) := by
  refine ⟨fun n => |r₀| + 1 + n, fun n => by linarith [le_abs_self r₀, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)], fun n => by simp, ?_⟩
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hT _ (by linarith [le_abs_self r₀, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
  have h1 : Tendsto (fun n : ℕ => ((t.sign * (|r₀| + 1 + n) : ℝ) : ℂ)) atTop (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have h3 : (fun n : ℕ => ‖((t.sign * (|r₀| + 1 + n) : ℝ) : ℂ)‖) = fun n : ℕ => |r₀| + 1 + n := by
      funext n
      have a : |t.sign| = 1 := by cases t <;> norm_num [Side.sign, Side.select]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, a, one_mul, abs_of_nonneg (by positivity)]
    rw [h3]
    exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact OnePoint.tendsto_coe_infty.comp h1

/-- The own bank beyond `r₀`, with the goal. -/
def ow (t : Side) (r₀ : ℝ) : Set Sph := insert pole ((fun r : ℝ => realPt (t.sign * r)) '' Ioi r₀)

theorem ow_cl (t : Side) (r₀ : ℝ) : ow t r₀ ⊆ closure half := by
  rintro p (rfl | ⟨r, -, rfl⟩)
  exacts [N17_2Chart.pole_mem, realPt_mem _]

theorem ow_conn (t : Side) (r₀ : ℝ) : IsPreconnected (ow t r₀) := by
  have c : Continuous fun r : ℝ => realPt (t.sign * r) := real_cont.comp (continuous_const.mul continuous_id)
  refine (isPreconnected_Ioi.image _ c.continuousOn).subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  obtain ⟨v, h1, -, h2⟩ := ray_inf t (T := univ) (r₀ := r₀) fun _ _ => mem_univ _
  exact mem_closure_of_tendsto (h2.mono_right nhdsWithin_le_nhds) (Eventually.of_forall fun n => ⟨v n, h1 n, rfl⟩)

/-- **The lane and the domain agree along a connected set of the line with the goal, off the path.** -/
theorem cmp_gen (S : Sit t φ V W X P R) (hf : Extended f half R) {T : Set Sph} (hT : IsPreconnected T) (hTc : T ⊆ closure half) (hTp : pole ∈ T)
    (hTo : ∀ p ∈ T, p ∉ half) (hn : ∀ p ∈ T, φ p ∉ P) : Cmp f φ R V T := by
  have hVK : V ⊆ half \ (W ∪ X) := N11_4Ssn.comp_sub S.comp
  have hKn : ∀ p ∈ T, p ∉ hat φ P := fun p hp h => hn p hp h.2
  set Aa : Set Sph := half ∩ φ ⁻¹' R with hAa
  have eA : φ '' Aa = R := by rw [hAa, image_inter_preimage, S.image_half]; exact inter_eq_right.2 S.rsub
  have hpA : pole ∈ closure Aa := S.cl_of inter_subset_left N17_2Chart.pole_mem (by rw [eA]; exact S.goal)
  have offR : ∀ p, p ∈ W ∪ X ∪ P → p ∉ R := fun p hp h => (N11_4Ssn.comp_sub S.region h).2 hp
  have hAK : Aa ⊆ half \ hat φ P := fun p hp => ⟨hp.1, fun h => offR _ (Or.inr h.2) hp.2⟩
  obtain ⟨a, ha⟩ : Aa.Nonempty := by
    by_contra k
    rw [not_nonempty_iff_eq_empty.1 k, closure_empty] at hpA; exact hpA
  have cA : IsPreconnected Aa := N11_4Tfr.ret_conn S.chart S.sub (N11_4Ssn.comp_conn S.region) S.rsub
  set C := connectedComponentIn (half \ hat φ P) a with hCd
  have aC : a ∈ C := mem_connectedComponentIn (hAK ha)
  have hCs : C ⊆ half \ hat φ P := connectedComponentIn_subset _ _
  have h1 : Aa ⊆ C := cA.subset_connectedComponentIn ha hAK
  have h2 : C ⊆ Aa := by
    have : φ '' C ⊆ R := by
      refine N11_4Ssn.comp_max S.region (isPreconnected_connectedComponentIn.image φ (S.cont.mono fun p hp => subset_closure (hCs hp).1)) ?_ ⟨_, mem_image_of_mem φ aC, ha.2⟩
      rintro _ ⟨p, hp, rfl⟩
      have k := hVK (S.image_half ▸ mem_image_of_mem φ (hCs hp).1)
      exact ⟨k.1, fun h => h.elim k.2 fun h => (hCs hp).2 ⟨subset_closure (hCs hp).1, h⟩⟩
    exact fun p hp => ⟨(hCs hp).1, this (mem_image_of_mem φ hp)⟩
  refine ⟨hf, S.rsub.trans S.sub, S.chart, S.sub, S.inj, S.rsub, hTc, fun p hp => ?_, fun p hp h => ?_⟩
  · filter_upwards [spread S.hat_closed hT hTc hKn hTp (closure_mono h1 hpA) hp] with y hy using (h2 hy).2
  · obtain ⟨q, hq, e⟩ := S.image_half.symm ▸ S.rsub h
    exact hTo p hp (S.inj (subset_closure hq) (hTc hp) e ▸ hq)

/-- **The wall in order.** -/
theorem wall_order (S : Sit t φ V W X P R) (hf : Extended f half R) (hg : f pole = φ pole) (h0 : f (pt 0) ∈ P)
    (hW : ∀ p ∈ W, p ≠ φ pole → ∃ r : ℝ, 0 ≤ t.sign * r ∧ φ (realPt r) = p) :
    ∃ r₀ : ℝ, 0 ≤ r₀ ∧ φ (realPt (t.sign * r₀)) ∈ P ∧ (∀ r, r₀ < r → φ (realPt (t.sign * r)) ∉ P) ∧
      ∃ g : ℝ → ℝ, ContinuousOn g (Ici r₀) ∧ StrictMonoOn g (Ici r₀) ∧ 0 ≤ g r₀ ∧ (∀ r, r₀ ≤ r → f (realPt (t.sign * g r)) = φ (realPt (t.sign * r))) ∧
        ∀ y, 0 ≤ y → y ≤ g r₀ → f (realPt (t.sign * y)) ∈ W → f (realPt (t.sign * y)) ∈ P := by
  have s := sign_sq t
  have sq : ∀ r : ℝ, t.sign * (t.sign * r) = r := fun r => by rw [← mul_assoc, s, one_mul]
  have ri : ∀ a b : ℝ, realPt a = realPt b → a = b := fun a b h => Complex.ofReal_injective (OnePoint.coe_injective h)
  have rc : Continuous fun r : ℝ => realPt (t.sign * r) := real_cont.comp (continuous_const.mul continuous_id)
  have cφ : Continuous fun r : ℝ => φ (realPt (t.sign * r)) := continuousOn_univ.1 (S.cont.comp rc.continuousOn fun y _ => realPt_mem _)
  have cf : Continuous fun r : ℝ => f (realPt (t.sign * r)) := continuousOn_univ.1 (hf.2.comp rc.continuousOn fun y _ => realPt_mem _)
  -- the last touch
  set A : Set ℝ := {r | 0 ≤ r ∧ φ (realPt (t.sign * r)) ∈ P} with hA
  have cA : IsClosed A := isClosed_Ici.inter (S.closed.preimage cφ)
  have zA : (0 : ℝ) ∈ A := ⟨le_rfl, by rw [mul_zero, N7_3Fin.realPt_zero]; exact S.zero⟩
  have bA : BddAbove A := by
    by_contra k
    have ex : ∀ n : ℕ, ∃ r ∈ A, (n : ℝ) < r := fun n => by
      by_contra k'; push Not at k'; exact k ⟨n, k'⟩
    choose v v1 v2 using ex
    have h1 : Tendsto (fun n : ℕ => ((t.sign * v n : ℝ) : ℂ)) atTop (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have h3 : (fun n : ℕ => ‖((t.sign * v n : ℝ) : ℂ)‖) = v := by
        funext n
        have a : |t.sign| = 1 := by cases t <;> norm_num [Side.sign, Side.select]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, a, one_mul, abs_of_nonneg (v1 n).1]
      rw [h3]
      exact tendsto_atTop_mono (fun n => (v2 n).le) tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n => φ (realPt (t.sign * v n))) atTop (𝓝 (φ pole)) :=
      (S.cont pole N17_2Chart.pole_mem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨OnePoint.tendsto_coe_infty.comp h1, Eventually.of_forall fun n => realPt_mem _⟩)
    exact S.far (S.closed.mem_of_tendsto h2 (Eventually.of_forall fun n => (v1 n).2))
  set r₀ := sSup A with hr
  have r0A : r₀ ∈ A := cA.csSup_mem ⟨0, zA⟩ bA
  have up : ∀ r, r₀ < r → φ (realPt (t.sign * r)) ∉ P := fun r h k => absurd (le_csSup bA ⟨r0A.1.trans h.le, k⟩) (not_le.2 h)
  -- the comparison with the lane
  have H := cmp_gen S hf (T := ow t r₀) (ow_conn t r₀) (ow_cl t r₀) (Or.inl rfl)
    (by rintro p (rfl | ⟨r, -, rfl⟩); exacts [N17_2Comp.pole_not_mem_half, N7_3Fin.realPt_not_half _])
    (by rintro p (rfl | ⟨r, hr, rfl⟩); exacts [S.far, up r hr])
  obtain ⟨ψ, cψ, -, eψ, uψ⟩ := H.lift
  have pp : ψ pole = pole := (uψ pole N17_2Chart.pole_mem pole (Or.inl rfl) hg).symm
  have hJ : ({r : ℝ | r₀ < t.sign * r}).OrdConnected := by
    refine ⟨fun a ha b hb c hc => ?_⟩
    have ha : r₀ < t.sign * a := ha
    have hb : r₀ < t.sign * b := hb
    show r₀ < t.sign * c
    cases t <;> simp only [Side.sign] at ha hb ⊢ <;> linarith [hc.1, hc.2]
  obtain ⟨ρ, c, m, e, u⟩ := H.line hJ (fun r hr => Or.inr ⟨t.sign * r, hr, by show realPt _ = _; rw [sq]⟩) (fun r _ h => by
    rw [hg] at h; exact OnePoint.coe_ne_infty _ (S.inj N17_2Chart.pole_mem (realPt_mem r) h).symm)
  have mJ : ∀ {r : ℝ}, r₀ < r → t.sign * r ∈ {r : ℝ | r₀ < t.sign * r} := fun {r} hr => by show r₀ < t.sign * (t.sign * r); rw [sq]; exact hr
  set g₀ : ℝ → ℝ := fun r => t.sign * ρ (t.sign * r) with hg₀
  have cg : ContinuousOn g₀ (Ioi r₀) := continuousOn_const.mul (c.comp (continuous_const.mul continuous_id).continuousOn fun r hr => mJ hr)
  have mg : StrictMonoOn g₀ (Ioi r₀) := fun a ha b hb hab => by
    have h1 := @m _ (mJ ha) _ (mJ hb)
    have h2 := @m _ (mJ hb) _ (mJ ha)
    show t.sign * _ < t.sign * _
    cases t <;> simp only [Side.sign] at h1 h2 ⊢
    · have := h2 (by linarith); linarith
    · have := h1 (by linarith); linarith
  have eg : ∀ r, r₀ < r → f (realPt (t.sign * g₀ r)) = φ (realPt (t.sign * r)) := fun r hr => by rw [hg₀]; simp only [sq]; exact e _ (mJ hr)
  have ug : ∀ q ∈ closure half, ∀ r, r₀ < r → f q = φ (realPt (t.sign * r)) → q = realPt (t.sign * g₀ r) := fun q hq r hr h => by
    rw [hg₀]; simp only [sq]; exact u q hq _ (mJ hr) h
  -- towards the goal the clock runs to infinity
  have far : ∀ M : ℝ, ∃ r, r₀ < r ∧ M < g₀ r := by
    intro M
    by_contra k
    push Not at k
    obtain ⟨v, v1, v2, v3⟩ := ray_inf t (T := ow t r₀) (r₀ := r₀) fun r hr => Or.inr ⟨r, hr, rfl⟩
    have h1 := (cψ pole (Or.inl rfl)).tendsto.comp v3
    rw [pp] at h1
    have w1 : r₀ < v 0 := v1 0
    set B : Set Sph := pt '' Metric.closedBall 0 (|M| + |g₀ (v 0)|) with hB
    have cB : IsClosed B := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    have nB : pole ∉ B := by rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty _ hw
    obtain ⟨n, hn⟩ := (h1.eventually (cB.isOpen_compl.mem_nhds nB)).exists
    refine hn ?_
    show ψ (realPt (t.sign * v n)) ∈ B
    rw [← uψ _ (realPt_mem _) _ (Or.inr ⟨_, v1 n, rfl⟩) (e _ (mJ (v1 n)))]
    refine ⟨_, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have l1 := k _ (v1 n)
    have l2 := mg.monotoneOn w1 (v1 n) (v2 n)
    have a : |g₀ (v n)| = |ρ (t.sign * v n)| := by
      rw [hg₀, abs_mul, show |t.sign| = 1 by cases t <;> norm_num [Side.sign, Side.select], one_mul]
    rw [← a, abs_le]
    constructor
    · linarith [neg_abs_le (g₀ (v 0)), abs_nonneg M]
    · linarith [abs_nonneg (g₀ (v 0)), le_abs_self M]
  have pos : ∀ r, r₀ < r → 0 ≤ g₀ r := fun r hr => by
    by_contra k
    obtain ⟨r', h1, h2⟩ := far 0
    have hrr : r ≤ r' := by
      by_contra k'
      exact absurd (mg.monotoneOn h1 hr (not_le.1 k').le) (not_le.2 ((not_le.1 k).trans h2))
    obtain ⟨v, hv, e'⟩ := intermediate_value_Icc hrr (cg.mono fun v hv => hr.trans_le hv.1) ⟨(not_le.1 k).le, h2.le⟩
    have h3 := eg v (hr.trans_le hv.1)
    rw [e', mul_zero, N7_3Fin.realPt_zero] at h3
    exact up v (hr.trans_le hv.1) (h3 ▸ h0)
  -- the value at the last touch
  set l := sInf (g₀ '' Ioi r₀) with hl
  have bl : BddBelow (g₀ '' Ioi r₀) := ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact pos r hr⟩
  have tl : Tendsto g₀ (𝓝[>] r₀) (𝓝 l) := mg.monotoneOn.tendsto_nhdsGT bl
  have ll : ∀ r, r₀ < r → l < g₀ r := fun r hr => by
    obtain ⟨v, h1, h2⟩ := exists_between hr
    exact (csInf_le bl ⟨v, h1, rfl⟩).trans_lt (mg h1 hr h2)
  have l0 : 0 ≤ l := le_csInf ⟨_, r₀ + 1, by show r₀ < r₀ + 1; linarith, rfl⟩ (by rintro _ ⟨r, hr, rfl⟩; exact pos r hr)
  have el : f (realPt (t.sign * l)) = φ (realPt (t.sign * r₀)) := by
    have h1 : Tendsto (fun r => f (realPt (t.sign * g₀ r))) (𝓝[>] r₀) (𝓝 (f (realPt (t.sign * l)))) := (cf.tendsto l).comp tl
    have h2 : Tendsto (fun r => φ (realPt (t.sign * r))) (𝓝[>] r₀) (𝓝 (φ (realPt (t.sign * r₀)))) := (cφ.tendsto r₀).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr using (eg r hr).symm
  let g := Function.update g₀ r₀ l
  have ga : g r₀ = l := Function.update_self _ _ _
  have gb : ∀ r, r₀ < r → g r = g₀ r := fun r hr => Function.update_of_ne hr.ne' _ _
  refine ⟨r₀, r0A.1, r0A.2, up, g, ?_, ?_, ga ▸ l0, ?_, ?_⟩
  · intro r hr
    rcases (show r₀ ≤ r from hr).eq_or_lt with rfl | hr
    · rw [continuousWithinAt_update_same]
      exact tl.mono_left (nhdsWithin_mono _ fun x hx => lt_of_le_of_ne hx.1 (Ne.symm hx.2))
    · have h1 : ContinuousAt g₀ r := (cg r hr).continuousAt (Ioi_mem_nhds hr)
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hr] with v hv using (gb v hv).symm
  · intro a ha b hb hab
    have hb' : r₀ < b := lt_of_le_of_lt ha hab
    rw [gb b hb']
    rcases (show r₀ ≤ a from ha).eq_or_lt with rfl | ha'
    · rw [ga]; exact ll b hb'
    · rw [gb a ha']; exact mg ha' hb' hab
  · intro r hr
    rcases hr.eq_or_lt with rfl | hr
    · rw [ga, el]
    · rw [gb r hr, eg r hr]
  · intro y hy hyl hw
    rw [ga] at hyl
    have ne : f (realPt (t.sign * y)) ≠ φ pole := fun k => by
      have := uψ _ (realPt_mem _) pole (Or.inl rfl) k
      rw [pp] at this
      exact OnePoint.coe_ne_infty _ this
    obtain ⟨r, hr, er⟩ := hW _ hw ne
    by_contra hn
    set r' := t.sign * r with hr'
    have err : r = t.sign * r' := (sq r).symm
    rw [err] at er
    rcases lt_trichotomy r' r₀ with k | k | k
    · rcases hr.eq_or_lt with k0 | k0
      · exact hn (by rw [← er, ← k0, mul_zero, N7_3Fin.realPt_zero]; exact S.zero)
      refine S.no_link (r := t.sign * r') (l := t.sign * r₀) (by rw [sq]; exact k0) (by rw [sq, sq]; exact k) r0A.2 (by rw [er]; exact hn) ?_
      rw [er]
      exact ((hf.2 _ (realPt_mem _)).mono subset_closure).mem_closure (realPt_mem _) hf.1.2.2.1.mapsTo
    · exact hn (by rw [← er, k]; exact r0A.2)
    · have h1 := ri _ _ (ug _ (realPt_mem _) r' k er.symm)
      have h2 : y = g₀ r' := by rw [← sq y, h1, sq]
      linarith [ll r' k]

end IGBlueprint.Lib.N11_4Sre
