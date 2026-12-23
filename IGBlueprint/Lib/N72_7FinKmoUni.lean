import IGBlueprint.Lib.N72_7FinFljJor
import IGBlueprint.Lib.N72_7FinKfaInj
import IGBlueprint.Lib.N72_7FinFlmAsm

/-!
# Node 72.7, `MisLo`: no two accesses on one side of the driver

`pok`: the pocket of two accesses to one point, with its place in the half-plane. `uni`: two accesses `a < b` to one point `q`, with no copy of the driver in `[a, b]`, do not exist
at a time `u`, if the past has no dead end at a time `v ≤ u` and the path is at no copy of `q` in `[v, u]`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_7Fin.Kmo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverTip_exp)
open IGBlueprint.Lib.N23_1Fin (AllGen traceSet_disjoint tip_mem_traceSet continuous_coverTip)
open IGBlueprint.Lib.N72_3Fin.Lap (em em_cont em_diff em_bij em_off em_near)
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_7Fin.Flk
open IGBlueprint.Lib.N72_7Fin.Kfa (Bas tip_nmem tpi_ne)

variable {r : Radial}

/-- **The pocket of two accesses to one point**, with the clause that only points under the half circle go to its inside. (ADAPTED COPY of `Flk.pocket`.) -/
theorem pok {θ : Angle} {T : ℝ≥0} (g : AllGen θ) {x y : ℝ} (hxy : x < y) (he : em θ T x = em θ T y) :
    ∃ G : Set ℂ, IsOpen G ∧ Bornology.IsBounded G ∧ (∀ z ∈ G, 0 < z.im) ∧
      (∀ w ∈ frontier G, w = em θ T x ∨ Complex.exp (Complex.I * w) ∈ radialDomain θ T) ∧ (∀ t ∈ Ioo x y, em θ T (t : ℂ) ∈ closure G) ∧
      ∀ z : ℂ, 0 < z.im → em θ T z ∈ G → ‖z - ((x + y) / 2 : ℝ)‖ ≤ (y - x) / 2 := by
  set c := (x + y) / 2 with hcd
  set ρ := (y - x) / 2 with hρd
  have hρ : 0 < ρ := by rw [hρd]; linarith
  have e0 : hc c ρ 0 = (y : ℂ) := by rw [hc_zero]; congr 1; rw [hcd, hρd]; ring
  have e1 : hc c ρ 1 = (x : ℂ) := by rw [hc_one]; congr 1; rw [hcd, hρd]; ring
  have hcp : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (hc c ρ u).im := fun u hu => by
    rw [hc_im]; exact mul_nonneg hρ.le (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu.1) (by nlinarith [Real.pi_pos, hu.2]))
  have hF := em_cont (T := T) g
  have hB := em_bij (T := T) g
  let l : ℝ → ℂ := fun u => em θ T (hc c ρ u)
  have hlc : ContinuousOn l (Icc 0 1) := hF.comp hc_cont.continuousOn hcp
  have hl0 : l 0 = em θ T x := by simp only [l]; rw [e0, he]
  have hl1 : l 1 = em θ T x := by simp only [l]; rw [e1]
  have hli : InjOn l (Ico 0 1) := by
    intro a ha b hb h
    rcases ha.1.eq_or_lt with ha0 | ha0 <;> rcases hb.1.eq_or_lt with hb0 | hb0
    · rw [← ha0, ← hb0]
    · rw [← ha0, hl0] at h; exact (em_off g (hc_pos hρ ⟨hb0, hb.2⟩) x h.symm).elim
    · rw [← hb0, hl0] at h; exact (em_off g (hc_pos hρ ⟨ha0, ha.2⟩) x h).elim
    · exact hc_inj hρ ⟨ha.1, ha.2.le⟩ ⟨hb.1, hb.2.le⟩ (hB.injOn (hc_pos hρ ⟨ha0, ha.2⟩) (hc_pos hρ ⟨hb0, hb.2⟩) h)
  have hJ := N74_1Jordan.jordan_of_loop hlc hli (hl0.trans hl1.symm)
  have hJq : ∀ w ∈ l '' Icc 0 1, w = em θ T x ∨ Complex.exp (Complex.I * w) ∈ radialDomain θ T := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hu.1.eq_or_lt with h | h
    · left; rw [← h, hl0]
    rcases hu.2.eq_or_lt with h' | h'
    · left; rw [h', hl1]
    · right; exact hB.mapsTo (hc_pos hρ ⟨h, h'⟩)
  obtain ⟨G, E, hGo, hEo, -, -, -, hGb, hGH, hd, hu, hfr, R, hR⟩ := InteractingSLE.ZhanGT4.exists_inside_of_subset_Hbar hJ (by
    rintro _ ⟨u, hu, rfl⟩
    have := (N23_1.radialCoverInv_spec g.cont (g.gen0 T)).2.2.1 (N72_3Fin.Lap.em_nonneg (θ := θ) (T := T) (hcp u hu))
    exact this)
  have hdis : ∀ A : Set ℂ, A ⊆ QuantumZipper.H → (∀ z ∈ A, ‖z - c‖ ≠ ρ) → em θ T '' A ⊆ G ∪ E := by
    rintro A hA h _ ⟨z, hz, rfl⟩
    rw [← hu]
    rintro ⟨u, hu, e⟩
    rcases hu.1.eq_or_lt with h1 | h1
    · rw [← h1, hl0] at e; exact em_off g (hA hz) x e.symm
    rcases hu.2.eq_or_lt with h2 | h2
    · rw [h2, hl1] at e; exact em_off g (hA hz) x e.symm
    · exact h z hz (by rw [← hB.injOn (hc_pos hρ ⟨h1, h2⟩) (hA hz) e]; exact hc_norm hρ u)
  have hOE : em θ T '' {z : ℂ | 0 < z.im ∧ ρ < ‖z - c‖} ⊆ E := by
    obtain ⟨C, hC⟩ := em_near (T := T) g
    refine IsPreconnected.subset_right_of_subset_union hGo hEo hd (hdis _ (fun z hz => hz.1) fun z hz => hz.2.ne') ?_
      ((out_pre hρ).image _ ((em_diff g).continuousOn.mono fun z hz => hz.1))
    set M : ℝ := |R| + |C| + |c| + ρ + 1 with hM
    have hM0 : 0 < M := by positivity
    have hn : ‖((c : ℂ) + (M : ℂ) * Complex.I) - c‖ = M := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hM0.le]
    have him : ((c : ℂ) + (M : ℂ) * Complex.I).im = M := by simp
    refine ⟨em θ T (c + (M : ℂ) * Complex.I), ⟨_, ⟨by rw [him]; exact hM0, by rw [hn, hM]; linarith [abs_nonneg R, abs_nonneg C, abs_nonneg c]⟩, rfl⟩, hR _ ?_⟩
    have h1 := hC _ (by rw [him]; exact hM0.le)
    have h2 := (Complex.abs_im_le_norm _).trans h1
    rw [Complex.sub_im, show (2 * π * ((c : ℂ) + (M : ℂ) * Complex.I)).im = 2 * π * M by
      rw [show (2 * π * ((c : ℂ) + (M : ℂ) * Complex.I) : ℂ) = ((2 * π : ℝ) : ℂ) * (c + (M : ℂ) * Complex.I) by push_cast; ring, Complex.im_ofReal_mul, him]] at h2
    have h3 := (abs_le.1 h2).1
    have h4 := (le_abs_self _).trans (Complex.abs_im_le_norm (em θ T (c + (M : ℂ) * Complex.I)))
    have h5 : M ≤ 2 * π * M := by nlinarith [Real.pi_gt_three]
    linarith [le_abs_self R, le_abs_self C, abs_nonneg c]
  have hIG : em θ T '' {z : ℂ | 0 < z.im ∧ ‖z - c‖ < ρ} ⊆ G := by
    refine IsPreconnected.subset_left_of_subset_union hGo hEo hd (hdis _ (fun z hz => hz.1) fun z hz => hz.2.ne) ?_
      (in_pre.image _ ((em_diff g).continuousOn.mono fun z hz => hz.1))
    have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hUo : IsOpen {z : ℂ | Complex.exp (Complex.I * z) ∈ radialDomain θ T} :=
      (RadGen.isOpen_radialDomain (RadSew.contW g.cont T)).preimage (by fun_prop)
    have hm : l (1 / 2) ∈ closure G := by
      have : l (1 / 2) ∈ frontier G := by rw [hfr]; exact ⟨_, Ioo_subset_Icc_self hh, rfl⟩
      exact frontier_subset_closure this
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hm _ hUo (hB.mapsTo (hc_pos hρ hh))
    obtain ⟨z, hz, rfl⟩ := hB.surjOn hw1
    refine ⟨_, ⟨z, ⟨hz, ?_⟩, rfl⟩, hw2⟩
    rcases lt_trichotomy ‖z - c‖ ρ with h | h | h
    · exact h
    · exfalso
      obtain ⟨u, hu', rfl⟩ := hc_mem hz h
      have : l u ∈ (l '' Icc 0 1)ᶜ := by rw [hu]; exact Or.inl hw2
      exact this ⟨u, Ioo_subset_Icc_self hu', rfl⟩
    · exact (disjoint_left.1 hd hw2 (hOE ⟨z, ⟨hz, h⟩, rfl⟩)).elim
  refine ⟨G, hGo, hGb, fun z hz => hGH hz, by rw [hfr]; exact hJq, fun t ht => ?_, fun z hz hzG => ?_⟩
  swap
  · by_contra! hlt
    exact (disjoint_left.1 hd hzG (hOE ⟨z, ⟨hz, hlt⟩, rfl⟩)).elim
  refine closure_mono hIG ?_
  have h1 : ContinuousWithinAt (em θ T) {z : ℂ | 0 < z.im ∧ ‖z - c‖ < ρ} t := (hF t (by simp)).mono fun z hz => (show 0 < z.im from hz.1).le
  refine h1.mem_closure_image ?_
  refine mem_closure_iff_nhdsWithin_neBot.2 ?_
  have h2 : (t : ℂ) ∈ ball (c : ℂ) ρ := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt, hcd, hρd]
    constructor <;> linarith [ht.1, ht.2]
  have h3 : {z : ℂ | 0 < z.im ∧ ‖z - c‖ < ρ} = QuantumZipper.H ∩ ball (c : ℂ) ρ := by ext z; simp [dist_eq_norm, QuantumZipper.H]
  rw [h3, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h2))]
  exact mem_closure_iff_nhdsWithin_neBot.1 (N72_3Fin.Lap.real_adh t)

/-- **No two accesses to one point on one side of the driver.** -/
theorem uni (h : Bas r) {u v : ℝ≥0} (hvu : v ≤ u) (hT : Thru r v) {a b : ℝ} (hab : a < b) (he : em r.W u a = em r.W u b) (hm : ∀ m : ℤ, (m : ℝ) ∉ Icc a b)
    (hq : ∀ s ∈ Icc v u, ∀ m : ℤ, radialCoverTip r.W s + 2 * π * m ≠ em r.W u a) : False := by
  have hA := h.gen
  obtain ⟨G, hGo, hGb, hGH, hfr, hin, hpl⟩ := pok hA hab he
  set q := em r.W u a with hqd
  have hcop : ∀ (s : ℝ≥0) (m : ℤ), radialCoverTip r.W s + 2 * π * m = r.W 0 + 2 * π * (cv r s + m) := fun s m => by rw [tip_cv]; ring
  -- a copy of the tip on `[v, u]` is not on the edge
  have hedge : ∀ s ∈ Icc v u, ∀ m : ℤ, radialCoverTip r.W s + 2 * π * m ∉ frontier G := fun s hs m hf => by
    rcases hfr _ hf with e | e
    · exact hq s hs m e
    · exact tip_nmem h hs.2 m e
  -- the copies of the tip at `u` are outside
  have htip : ∀ m : ℤ, radialCoverTip r.W u + 2 * π * m ∉ G := fun m hG => by
    have e1 : em r.W u ((m : ℝ) : ℂ) = radialCoverTip r.W u + 2 * π * m := by
      have h1 := N72_3Fin.Lap.em_int (T := u) hA 0 m
      rw [zero_add] at h1
      rw [show (((m : ℝ)) : ℂ) = ((m : ℤ) : ℂ) by push_cast; rfl, h1]
      congr 1
      unfold N72_3Fin.Lap.em; simp; rfl
    have h1 : ContinuousWithinAt (em r.W u) {z : ℂ | 0 < z.im} ((m : ℝ) : ℂ) := (em_cont (T := u) hA _ (by simp)).mono fun z hz => (show 0 < z.im from hz).le
    have h2 : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] ((m : ℝ) : ℂ), em r.W u z ∈ G := h1.eventually (hGo.mem_nhds (by rw [e1]; exact hG))
    have h3 : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.im}] ((m : ℝ) : ℂ), (b - a) / 2 < ‖z - ((a + b) / 2 : ℝ)‖ := by
      refine mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const (by fun_prop)).mem_nhds ?_)
      show (b - a) / 2 < ‖((m : ℝ) : ℂ) - ((a + b) / 2 : ℝ)‖
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, lt_abs]
      by_contra! hc
      exact hm m ⟨by linarith [hc.2], by linarith [hc.1]⟩
    have : (𝓝[{z : ℂ | 0 < z.im}] ((m : ℝ) : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (N72_3Fin.Lap.real_adh (m : ℝ))
    obtain ⟨z, ⟨z1, z2⟩, z3⟩ := ((h2.and h3).and self_mem_nhdsWithin).exists
    exact absurd (hpl z z3 z1) (not_le.2 z2)
  have hcc : ∀ m : ℤ, Continuous fun s => radialCoverTip r.W s + 2 * π * m := fun m => (continuous_coverTip hA).add continuous_const
  have hlate : ∀ (m : ℤ), ∀ s ∈ Icc v u, radialCoverTip r.W s + 2 * π * m ∉ G := fun m s hs hG => by
    obtain ⟨_, ⟨w, hw, rfl⟩, hwf⟩ := N21_3.inter_frontier_nonempty_of_isPreconnected (isPreconnected_Icc.image _ (hcc m).continuousOn) ⟨s, hs, rfl⟩ hG ⟨u, ⟨hvu, le_rfl⟩, rfl⟩ (htip m)
    exact hedge w hw m hwf
  have hoff : ∀ (m : ℤ) (s : ℝ≥0), s ≤ u → radialCoverTip r.W s + 2 * π * m ∉ G := fun m s hs => by
    rcases le_total v s with h1 | h1
    · exact hlate m s ⟨h1, hs⟩
    have hreal : (r.W 0 + 2 * π * ((0 : ℂ) + m) : ℂ) ∉ G := fun hx => by
      have := hGH _ hx
      rw [show (r.W 0 + 2 * π * ((0 : ℂ) + m) : ℂ) = ((r.W 0 + 2 * π * (0 + m) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im] at this
      exact lt_irrefl _ this
    have hvcl : radialCoverTip r.W v + 2 * π * m ∉ closure G := fun hc =>
      hedge v ⟨le_rfl, hvu⟩ m ⟨hc, by rw [hGo.interior_eq]; exact hlate m v ⟨le_rfl, hvu⟩⟩
    let A : ℂ → ℂ := fun w => r.W 0 + 2 * π * (w + m)
    have hAc : Continuous A := by fun_prop
    have h2p : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hAi : ∀ w, (A w - r.W 0) / (2 * π) - m = w := fun w => by simp only [A]; field_simp; ring
    have hbd : Bornology.IsBounded (A ⁻¹' G) := by
      refine (((LipschitzWith.isBounded_image (K := ‖((2 * π : ℂ))⁻¹‖₊) (f := fun z : ℂ => (z - r.W 0) / (2 * π) - m) ?_ hGb))).subset fun w hw => ⟨A w, hw, hAi w⟩
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [dist_eq_norm, dist_eq_norm, show (a - r.W 0) / (2 * π) - m - ((b - r.W 0) / (2 * π) - m) = (2 * π : ℂ)⁻¹ * (a - b) by ring, norm_mul]; rfl
    have hr := hT (A ⁻¹' G) ((q - r.W 0) / (2 * π) - m) (hGo.preimage hAc) hbd (fun w hw => ?_) (fun h0 => hreal h0)
      (fun hc => hvcl (by rw [hcop]; exact map_mem_closure (f := A) hAc hc fun z hz => hz)) s h1
    · rw [hcop]; exact hr
    · rcases hfr _ (hAc.frontier_preimage_subset _ hw) with e | e
      · left; rw [← e, hAi]
      · right
        have e' : Complex.exp (Complex.I * (r.W 0 + 2 * π * (w + m))) ∈ radialDomain r.W u := e
        rw [exp_turn, ← N23_1Fin.cis_eq_exp] at e'
        exact N23_1.radialDomain_mono_of_generated (hA.gen0 v) (hA.gen0 u) hvu e'
  refine QuantumZipper.CA.Car.not_forall_eq_const_Ioo (em_diff (T := u) hA) (em_bij hA).injOn (fun _ _ => rfl) (em_cont hA) hab q fun τ hτ => ?_
  have k1 := N23_1Fin.real_mem_liftSet hA.cont (hA.gen0 u) hA.tip0.continuousOn (r.W u + 2 * π * τ)
  rw [← em_val] at k1
  have k2 : em r.W u τ ∉ G := by
    rcases k1 with k1 | ⟨s, hs, e⟩
    · intro h3; have := hGH _ h3; rw [N23_1Fin.exp_mem_circle_iff.1 k1] at this; exact lt_irrefl _ this
    · rw [← radialCoverTip_exp hA.cont (hA.gen0 s)] at e
      obtain ⟨m, hm⟩ := N23_1.deck_eq_of_cover_exp_eq e.symm
      rw [hm]; exact hoff m s hs.2
  rcases hfr _ ⟨hin τ hτ, by rwa [hGo.interior_eq]⟩ with e | e
  · exact e
  · exact (traceSet_disjoint (hA.gen0 u) k1 e).elim

end IGBlueprint.Lib.N72_7Fin.Kmo
