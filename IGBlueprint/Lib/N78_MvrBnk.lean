import IGBlueprint.Lib.N78_MvrExt

/-!
# Node 78.1, one seed line alone: the banks

A chart in the exterior of the past up to `q`, read in the cover, along the ray. `bank_at`: near an inner point of a run in the direction `d` the
boundary values lie on the bank `d` (forward: left), and the time of the bank is the time of the ray. `cusp_at`: near a point where the chart first runs
backward and then forward, the boundary values pass from the end of the right bank to the beginning of the left bank, one period earlier.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Mvr

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N62_2Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N27_1Fin (Reads Lb Rb Bk Times bk_sub)
open IGBlueprint.Lib.N43_3Fin.Rst (Frm)
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {f gL ζ : ℂ → ℂ} {Z T : ℝ → ℝ} {e : PlaneRay} {q s t a b x₀ : ℝ} {d : Side} {r : ℝ → ℝ}

/-- **Two clocks of one arc agree.** -/
theorem clocks_eq (he : Fine e) {r₁ r₂ : ℝ → ℝ} (c1 : ContinuousOn r₁ (Ioo a b)) (c2 : ContinuousOn r₂ (Ioo a b))
    (i1 : InjOn r₁ (Ioo a b)) (i2 : InjOn r₂ (Ioo a b)) (h : ∀ x ∈ Ioo a b, e.η (r₁ x) = e.η (r₂ x)) : ∀ x ∈ Ioo a b, r₁ x = r₂ x := by
  have key : ∀ {r₁ r₂ : ℝ → ℝ}, ContinuousOn r₁ (Ioo a b) → ContinuousOn r₂ (Ioo a b) → InjOn r₂ (Ioo a b) →
      (∀ x ∈ Ioo a b, e.η (r₁ x) = e.η (r₂ x)) → ∀ x ∈ Ioo a b, ¬ r₁ x < r₂ x := by
    intro r₁ r₂ c1 c2 i2 h x hx hlt
    obtain ⟨m, hm1, hm2⟩ := exists_between hlt
    have h1 : ∀ᶠ y in 𝓝 x, (r₁ y < m ∧ m < r₂ y) ∧ y ∈ Ioo a b :=
      (((c1.continuousAt (isOpen_Ioo.mem_nhds hx)).eventually (gt_mem_nhds hm1)).and
        ((c2.continuousAt (isOpen_Ioo.mem_nhds hx)).eventually (lt_mem_nhds hm2))).and (isOpen_Ioo.mem_nhds hx)
    obtain ⟨u, v, hu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
    obtain ⟨y, hy1, hy2⟩ := exists_between hu.2
    have hy : y ∈ Ioo u v := ⟨hu.1.trans hy1, hy2⟩
    have hne : r₂ x ≠ r₂ y := fun h0 => hy1.ne (i2 hx (hsub hy).2 h0)
    have hs2 : uIcc x y ⊆ Ioo u v := ordConnected_Ioo.uIcc_subset hu hy
    obtain ⟨w, hw, hwn⟩ := exists_new he.gen (s := m) (t₁ := min (r₂ x) (r₂ y)) (t₂ := max (r₂ x) (r₂ y))
      (le_min (hsub hu).1.2.le (hsub hy).1.2.le) (min_lt_max.2 hne)
    obtain ⟨y', hy', rfl⟩ := intermediate_value_uIcc (c2.mono fun y hy => (hsub (hs2 hy)).2) (show w ∈ uIcc (r₂ x) (r₂ y) from hw)
    have h3 := hsub (hs2 hy')
    exact hwn (Or.inr ⟨r₁ y', h3.1.1.le, h y' h3.2⟩)
  intro x hx
  exact le_antisymm (not_lt.1 (key c2 c1 i1 (fun y hy => (h y hy).symm) x hx)) (not_lt.1 (key c1 c2 i2 h x hx))

theorem Tm.inj (h : Tm z γ f d s t r) : InjOn r (Ioo s t) := fun x hx y hy hxy => by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · cases d
    · exact absurd hxy (h.dir x hx y hy h1).ne
    · exact absurd hxy (h.dir y hy x hx h1).ne'
  · exact h1
  · cases d
    · exact absurd hxy (h.dir y hy x hx h1).ne'
    · exact absurd hxy (h.dir x hx y hy h1).ne

/-- The clock of a bank is continuous along the chart. -/
theorem bank_cont (he : Fine e) (hf : Frm f z e q a b gL ζ Z) (hT : Times e q T) (hb : ∀ x ∈ Ioo a b, Z x ∈ Bk d e q) :
    ContinuousOn (fun x => T (Z x)) (Ioo a b) := fun x hx => by
  refine (N27_1Fin.line_tendsto he.line (l := 𝓝[Ioo a b] x) (S := fun x => T (Z x)) ?_)
  have h1 := (Psi_cont he.gen (hT.val _ (bk_sub (hb x hx))).1).tendsto
  have h2 : Tendsto (fun x : ℝ => (Z x : ℂ)) (𝓝[Ioo a b] x) (𝓝[{w : ℂ | 0 ≤ w.im}] (Z x : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto _).comp (hf.edge.cont x hx), Eventually.of_forall fun y => by simp⟩
  rw [← (hT.val _ (bk_sub (hb x hx))).2.1]
  refine (h1.comp h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hT.val _ (bk_sub (hb y hy))).2.1

theorem bank_eta (he : Fine e) (hf : Frm f z e q a b gL ζ Z) (hT : Times e q T) {x : ℝ} (hx : x ∈ Ioo a b) (hb : Z x ∈ Bk d e q) :
    e.η (T (Z x)) = f x - z := by
  have h1 := hT.val _ (bk_sub hb)
  rw [hf.value he hx h1.1, h1.2.1, he.exp]

/-- **On a bank the time of the ray is the time of the bank.** -/
theorem time_bank (he : Fine e) (hR : Reads hWin z γ e q) (hf : Frm f z e q a b gL ζ Z) (hT : Times e q T) {d' : Side} (hr : Tm z γ f d' a b r)
    (hq : ∀ x ∈ Ioo a b, r x ≤ q) (hb : ∀ x ∈ Ioo a b, Z x ∈ Bk d e q) : ∀ x ∈ Ioo a b, r x = T (Z x) := by
  refine clocks_eq he hr.cont (bank_cont he hf hT hb) hr.inj (fun x hx y hy hxy => ?_) fun x hx => ?_
  · exact hf.edge.mono.injOn hx hy (hT.inj (hb x hx) (hb y hy) hxy)
  · rw [bank_eta he hf hT hx (hb x hx), hr.val x hx, pos_plane he hR (hq x hx)]; ring

/-- The bank gives the direction. -/
theorem dir_bank (he : Fine e) (hR : Reads hWin z γ e q) (hf : Frm f z e q a b gL ζ Z) {d' : Side} (hr : Tm z γ f d' a b r)
    (hab : a < b) (hq : ∀ x ∈ Ioo a b, r x ≤ q) (hb : ∀ x ∈ Ioo a b, Z x ∈ Bk d e q) : d = d' := by
  obtain ⟨T, hT1, hT2, hT3⟩ := N27_1Fin.exists_times he q
  have hT : Times e q T := ⟨hT1, hT2, hT3⟩
  have h1 := time_bank he hR hf hT hr hq hb
  obtain ⟨x, hx1, hx2⟩ := exists_between hab
  obtain ⟨y, hy1, hy2⟩ := exists_between hx2
  have hx : x ∈ Ioo a b := ⟨hx1, hx2⟩
  have hy : y ∈ Ioo a b := ⟨hx1.trans hy1, hy2⟩
  have hZ := hf.edge.mono hx hy hy1
  cases d <;> cases d'
  · rfl
  · have h2 := hr.dir y hy x hx hy1
    rw [h1 x hx, h1 y hy] at h2
    exact absurd (hT3 (hb x hx) (hb y hy) hZ) (not_lt.2 h2.le)
  · have h2 := hr.dir x hx y hy hy1
    rw [h1 x hx, h1 y hy] at h2
    exact absurd (hT2 (hb x hx) (hb y hy) hZ) (not_lt.2 h2.le)
  · rfl

/-- At the tip of the past the time of the ray is `q`. -/
theorem tip_time (he : Fine e) (hR : Reads hWin z γ e q) (hf : Frm f z e q a b gL ζ Z) (hx : x₀ ∈ Ioo a b) (hZ : Z x₀ = -e.U q)
    {u v : ℝ} (hs : Ioo u v ⊆ Ioo a b) [(𝓝[Ioo u v] x₀).NeBot] (hT : Times e q T) {d' : Side} (hr : Tm z γ f d' u v r)
    (hq : ∀ x ∈ Ioo u v, r x ≤ q) (hb : ∀ x ∈ Ioo u v, Z x ∈ Bk d e q) (hc : ContinuousAt r x₀) : r x₀ = q := by
  have h5 := time_bank he hR (hf.sub hs) hT hr hq hb
  have l2 : Tendsto r (𝓝[Ioo u v] x₀) (𝓝 q) := by
    refine N27_1Fin.line_tendsto he.line ?_
    have h6 := (Psi_cont he.gen (vis_tip he.gen he.ne q)).tendsto
    rw [Psi_tip] at h6
    have h7 : Tendsto (fun x : ℝ => (Z x : ℂ)) (𝓝[Ioo u v] x₀) (𝓝[{w : ℂ | 0 ≤ w.im}] ((-e.U q : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun y => by simp⟩
      rw [← hZ]
      exact ((Complex.continuous_ofReal.tendsto _).comp (hf.edge.cont.continuousAt (isOpen_Ioo.mem_nhds hx)).tendsto).mono_left nhdsWithin_le_nhds
    refine (h6.comp h7).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [h5 x hx]
    exact (hT.val _ (bk_sub (hb x hx))).2.1
  exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) l2

/-- **The three pictures at a boundary point**, in the right sheet: inside a bank, at the first access, or at the tip. -/
theorem cases_at (he : Fine e) (hf : Frm f z e q a b gL ζ Z) (hx : x₀ ∈ Ioo a b) : ∃ gL' ζ' Z', Frm f z e q a b gL' ζ' Z' ∧
    ∃ δ > 0, Ioo (x₀ - δ) (x₀ + δ) ⊆ Ioo a b ∧
      ((∃ d, ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), Z' x ∈ Bk d e q) ∨
        ((∀ x ∈ Ioo x₀ (x₀ + δ), Z' x ∈ Lb e q) ∧ ∀ x ∈ Ioo (x₀ - δ) x₀, Z' x + 2 * π ∈ Rb e q) ∨
        (Z' x₀ = -e.U q ∧ ((∀ x ∈ Ioo x₀ (x₀ + δ), Z' x ∈ Rb e q) ∨ ∀ x ∈ Ioo (x₀ - δ) x₀, Z' x ∈ Lb e q))) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hX := N29_6Fin.X_mem he.gen q
  have h1 := sub_toIcoDiv_zsmul_mem_Ico hpi (-e.X q) (Z x₀ + e.U q)
  set m := toIcoDiv hpi (-e.X q) (Z x₀ + e.U q)
  rw [zsmul_eq_mul] at h1
  have hf' := hf.shift (-m)
  set Z' : ℝ → ℝ := fun x => Z x + 2 * π * ((-m : ℤ) : ℝ) with hZ'
  have h2 : Z' x₀ + e.U q ∈ Ico (-e.X q) (-e.X q + 2 * π) := by
    have : Z' x₀ + e.U q = Z x₀ + e.U q - m * (2 * π) := by simp only [hZ']; push_cast; ring
    rw [this]; exact h1
  have hc : ContinuousAt Z' x₀ := hf'.edge.cont.continuousAt (isOpen_Ioo.mem_nhds hx)
  have key : ∀ {lo hi : ℝ}, lo < Z' x₀ + e.U q → Z' x₀ + e.U q < hi →
      ∃ δ > 0, Ioo (x₀ - δ) (x₀ + δ) ⊆ Ioo a b ∧ ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), Z' x + e.U q ∈ Ioo lo hi := by
    intro lo hi h3 h4
    have h5 : ∀ᶠ x in 𝓝 x₀, Z' x + e.U q ∈ Ioo lo hi ∧ x ∈ Ioo a b :=
      ((hc.add continuousAt_const).eventually (isOpen_Ioo.mem_nhds ⟨h3, h4⟩)).and (isOpen_Ioo.mem_nhds hx)
    obtain ⟨δ, hδ, h6⟩ := Metric.eventually_nhds_iff.1 h5
    have h7 : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), dist x x₀ < δ := fun x hx => by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
    exact ⟨δ, hδ, fun x hx => (h6 (h7 x hx)).2, fun x hx => (h6 (h7 x hx)).1⟩
  rcases lt_trichotomy (Z' x₀ + e.U q) 0 with h3 | h3 | h3
  · rcases h2.1.eq_or_lt with h4 | h4
    · rcases hX.2.eq_or_lt with h8 | h8
      · -- the left bank is everything
        obtain ⟨δ, hδ, hs, h5⟩ := key (lo := -(4 * π)) (hi := 0) (by linarith) h3
        refine ⟨_, _, _, hf'.shift 1, δ, hδ, hs, Or.inr (Or.inr ⟨?_, Or.inr fun x hx' => ?_⟩)⟩
        · show Z' x₀ + 2 * π * ((1 : ℤ) : ℝ) = _
          push_cast; linarith
        · have hm : x ∈ Ioo (x₀ - δ) (x₀ + δ) := ⟨hx'.1, by linarith [hx'.2]⟩
          have h6 : Z' x < Z' x₀ := hf'.edge.mono (hs hm) hx hx'.2
          have h7 := (h5 x hm).1
          show Z' x + 2 * π * ((1 : ℤ) : ℝ) + e.U q ∈ Ioo (-e.X q) 0
          push_cast
          constructor <;> linarith
      obtain ⟨δ, hδ, hs, h5⟩ := key (lo := -(2 * π)) (hi := 0) (by linarith) h3
      refine ⟨_, _, _, hf', δ, hδ, hs, Or.inr (Or.inl ⟨fun x hx' => ?_, fun x hx' => ?_⟩)⟩
      · have hm : x ∈ Ioo (x₀ - δ) (x₀ + δ) := ⟨by linarith [hx'.1], hx'.2⟩
        have h6 : Z' x₀ < Z' x := hf'.edge.mono hx (hs hm) hx'.1
        exact ⟨by linarith, (h5 x hm).2⟩
      · have hm : x ∈ Ioo (x₀ - δ) (x₀ + δ) := ⟨hx'.1, by linarith [hx'.2]⟩
        have h6 : Z' x < Z' x₀ := hf'.edge.mono (hs hm) hx hx'.2
        have h7 := (h5 x hm).1
        refine ⟨?_, ?_⟩ <;> linarith
    · obtain ⟨δ, hδ, hs, h5⟩ := key h4 h3
      exact ⟨_, _, _, hf', δ, hδ, hs, Or.inl ⟨.left, h5⟩⟩
  · obtain ⟨δ, hδ, hs, h5⟩ := key (lo := -1) (hi := 2 * π - e.X q) (by linarith) (by linarith [h2.2])
    refine ⟨_, _, _, hf', δ, hδ, hs, Or.inr (Or.inr ⟨by linarith, Or.inl fun x hx' => ?_⟩)⟩
    have hm : x ∈ Ioo (x₀ - δ) (x₀ + δ) := ⟨by linarith [hx'.1], hx'.2⟩
    have h6 : Z' x₀ < Z' x := hf'.edge.mono hx (hs hm) hx'.1
    exact ⟨by linarith, (h5 x hm).2⟩
  · obtain ⟨δ, hδ, hs, h5⟩ := key h3 (hi := 2 * π - e.X q) (by linarith [h2.2])
    exact ⟨_, _, _, hf', δ, hδ, hs, Or.inl ⟨.right, h5⟩⟩

/-- **The bank at an inner point of a run.** -/
theorem bank_at (he : Fine e) (hR : Reads hWin z γ e q) (h : Cht z γ f s t) (hO : Out z γ f q) (hr : Tm z γ f d s t r) (hx : x₀ ∈ Ioo s t)
    (hlt : r x₀ < q) (hT : Times e q T) : ∃ a b gL ζ Z, x₀ ∈ Ioo a b ∧ Ioo a b ⊆ Ioo s t ∧ Frm f z e q a b gL ζ Z ∧
      (∀ x ∈ Ioo a b, Z x ∈ Bk d e q) ∧ ∀ x ∈ Ioo a b, r x < q ∧ r x = T (Z x) := by
  have h1 : ∀ᶠ x in 𝓝 x₀, r x < q ∧ x ∈ Ioo s t :=
    ((hr.cont.continuousAt (isOpen_Ioo.mem_nhds hx)).eventually (gt_mem_nhds hlt)).and (isOpen_Ioo.mem_nhds hx)
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
  have hs : s ≤ a ∧ b ≤ t := (Ioo_subset_Ioo_iff (hab.1.trans hab.2)).1 fun x hx => (hsub hx).2
  obtain ⟨gL, ζ, Z, hf⟩ := frm_of (h.sub hs.1 hs.2) he hR hO fun x hx => by
    rw [trace_eq he hR le_rfl, hr.val x (hsub hx).2]
    exact Or.inr ⟨r x, (hsub hx).1.le, rfl⟩
  obtain ⟨gL', ζ', Z', hf', δ, hδ, hδs, h2⟩ := cases_at he hf hab
  have hle : ∀ {u v : ℝ}, Ioo u v ⊆ Ioo a b → u < v → Tm z γ f d u v r := fun {u v} huv hlt => by
    have := (Ioo_subset_Ioo_iff hlt).1 huv
    exact hr.sub (hs.1.trans this.1) (this.2.trans hs.2)
  rcases h2 with ⟨d', h3⟩ | ⟨h3, h4⟩ | ⟨h3, h4 | h4⟩
  · have hq : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), r x ≤ q := fun x hx => (hsub (hδs hx)).1.le
    have hf2 := hf'.sub hδs
    have hr2 := hle hδs (by linarith)
    obtain rfl := dir_bank he hR hf2 hr2 (by linarith) hq h3
    exact ⟨x₀ - δ, x₀ + δ, _, _, _, ⟨by linarith, by linarith⟩, fun x hx => (hsub (hδs hx)).2, hf2, h3, fun x hx =>
      ⟨(hsub (hδs hx)).1, time_bank he hR hf2 hT hr2 hq h3 x hx⟩⟩
  · exfalso
    have s1 : Ioo x₀ (x₀ + δ) ⊆ Ioo a b := fun x hx => hδs ⟨by linarith [hx.1], hx.2⟩
    have s2 : Ioo (x₀ - δ) x₀ ⊆ Ioo a b := fun x hx => hδs ⟨hx.1, by linarith [hx.2]⟩
    have d1 := dir_bank (d := .left) he hR (hf'.sub s1) (hle s1 (by linarith)) (by linarith) (fun x hx => (hsub (s1 hx)).1.le) h3
    have hf3 := (hf'.shift 1).sub s2
    have d2 := dir_bank (d := .right) he hR hf3 (hle s2 (by linarith)) (by linarith) (fun x hx => (hsub (s2 hx)).1.le) (fun x hx => by
      show Z' x + 2 * π * ((1 : ℤ) : ℝ) ∈ Rb e q
      simpa using h4 x hx)
    exact absurd (d1.trans d2.symm) (by simp)
  · exfalso
    have s1 : Ioo x₀ (x₀ + δ) ⊆ Ioo a b := fun x hx => hδs ⟨by linarith [hx.1], hx.2⟩
    have : (𝓝[Ioo x₀ (x₀ + δ)] x₀).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT (by linarith)]; infer_instance
    exact hlt.ne (tip_time (d := .right) he hR hf' hab h3 s1 hT (hle s1 (by linarith)) (fun x hx => (hsub (s1 hx)).1.le) h4
      (hr.cont.continuousAt (isOpen_Ioo.mem_nhds hx)))
  · exfalso
    have s2 : Ioo (x₀ - δ) x₀ ⊆ Ioo a b := fun x hx => hδs ⟨hx.1, by linarith [hx.2]⟩
    have : (𝓝[Ioo (x₀ - δ) x₀] x₀).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT (by linarith)]; infer_instance
    exact hlt.ne (tip_time (d := .left) he hR hf' hab h3 s2 hT (hle s2 (by linarith)) (fun x hx => (hsub (s2 hx)).1.le) h4
      (hr.cont.continuousAt (isOpen_Ioo.mem_nhds hx)))

/-- **The point between a run backward and a run forward.** -/
theorem cusp_at (he : Fine e) (hR : Reads hWin z γ e q) (h : Cht z γ f s t) (hO : Out z γ f q) (hx : x₀ ∈ Ioo s t) {r₁ r₂ : ℝ → ℝ}
    (h₁ : Tm z γ f .right s x₀ r₁) (h₂ : Tm z γ f .left x₀ t r₂) (q₁ : ∃ x ∈ Ioo s x₀, r₁ x ≤ q) (q₂ : ∃ x ∈ Ioo x₀ t, r₂ x ≤ q) :
    ∃ δ > 0, ∃ gL ζ Z, Ioo (x₀ - δ) (x₀ + δ) ⊆ Ioo s t ∧ Frm f z e q (x₀ - δ) (x₀ + δ) gL ζ Z ∧
      (∀ x ∈ Ioo x₀ (x₀ + δ), Z x ∈ Lb e q) ∧ ∀ x ∈ Ioo (x₀ - δ) x₀, Z x + 2 * π ∈ Rb e q := by
  obtain ⟨a, ha, ha'⟩ := q₁
  obtain ⟨b, hb, hb'⟩ := q₂
  have hq1 : ∀ x ∈ Ioo a x₀, r₁ x ≤ q := fun x hx => (h₁.dir x ⟨ha.1.trans hx.1, hx.2⟩ a ha hx.1).le.trans ha'
  have hq2 : ∀ x ∈ Ioo x₀ b, r₂ x ≤ q := fun x hx => (h₂.dir x ⟨hx.1, hx.2.trans hb.2⟩ b hb hx.2).le.trans hb'
  have hs : Ioo a b ⊆ Ioo s t := Ioo_subset_Ioo ha.1.le hb.2.le
  have hab : x₀ ∈ Ioo a b := ⟨ha.2, hb.1⟩
  have hv1 : ∀ x ∈ Ioo a x₀, f x - z ∈ e.trace q := fun x hx => by
    rw [trace_eq he hR le_rfl, h₁.val x ⟨ha.1.trans hx.1, hx.2⟩]; exact Or.inr ⟨r₁ x, hq1 x hx, rfl⟩
  have hv2 : ∀ x ∈ Ioo x₀ b, f x - z ∈ e.trace q := fun x hx => by
    rw [trace_eq he hR le_rfl, h₂.val x ⟨hx.1, hx.2.trans hb.2⟩]; exact Or.inr ⟨r₂ x, hq2 x hx, rfl⟩
  have hc : ContinuousOn (fun x : ℝ => f x - z) (Ioo a b) :=
    (h.cont.comp (f := fun x : ℝ => (x : ℂ)) Complex.continuous_ofReal.continuousOn fun x hx => Or.inr ⟨x, hs hx, rfl⟩).sub continuousOn_const
  obtain ⟨gL, ζ, Z, hf⟩ := frm_of (h.sub ha.1.le hb.2.le) he hR hO fun x hx => by
    rcases lt_trichotomy x x₀ with h1 | h1 | h1
    · exact hv1 x ⟨hx.1, h1⟩
    · rw [h1]
      refine (closed_trace he q).mem_of_tendsto (((hc.continuousAt (isOpen_Ioo.mem_nhds hab)).tendsto).mono_left (nhdsWithin_le_nhds (s := Ioi x₀))) ?_
      filter_upwards [Ioo_mem_nhdsGT hb.1] with y hy using hv2 y hy
    · exact hv2 x ⟨h1, hx.2⟩
  obtain ⟨gL', ζ', Z', hf', δ, hδ, hδs, h2⟩ := cases_at he hf hab
  have i1 : Ioo (x₀ - δ) x₀ ⊆ Ioo a x₀ := fun x hx => ⟨(hδs ⟨hx.1, by linarith [hx.2]⟩).1, hx.2⟩
  have i2 : Ioo x₀ (x₀ + δ) ⊆ Ioo x₀ b := fun x hx => ⟨hx.1, (hδs ⟨by linarith [hx.1], hx.2⟩).2⟩
  have a1 : a ≤ x₀ - δ := ((Ioo_subset_Ioo_iff (by linarith)).1 i1).1
  have a2 : x₀ + δ ≤ b := ((Ioo_subset_Ioo_iff (by linarith)).1 i2).2
  have hr1 := h₁.sub (ha.1.le.trans a1) (le_refl x₀)
  have hr2 := h₂.sub (le_refl x₀) (a2.trans hb.2.le)
  have f1 := hf'.sub (i1.trans (Ioo_subset_Ioo_right hb.1.le))
  have f2 := hf'.sub (i2.trans (Ioo_subset_Ioo_left ha.2.le))
  have e2 : ∀ d, (∀ x ∈ Ioo x₀ (x₀ + δ), Z' x ∈ Bk d e q) → d = .left := fun d hd =>
    dir_bank he hR f2 hr2 (by linarith) (fun x hx => hq2 x (i2 hx)) hd
  have e1 : ∀ d, (∀ x ∈ Ioo (x₀ - δ) x₀, Z' x ∈ Bk d e q) → d = .right := fun d hd =>
    dir_bank he hR f1 hr1 (by linarith) (fun x hx => hq1 x (i1 hx)) hd
  rcases h2 with ⟨d', h3⟩ | ⟨h3, h4⟩ | ⟨h3, h4 | h4⟩
  · have b1 := e1 d' fun x hx => h3 x ⟨hx.1, by linarith [hx.2]⟩
    have b2 := e2 d' fun x hx => h3 x ⟨by linarith [hx.1], hx.2⟩
    exact absurd (b1.symm.trans b2) (by simp)
  · exact ⟨δ, hδ, _, _, _, hδs.trans hs, hf'.sub hδs, h3, h4⟩
  · exact absurd (e2 .right h4) (by simp)
  · exact absurd (e1 .left h4) (by simp)

end IGBlueprint.Lib.N78_Mvr
