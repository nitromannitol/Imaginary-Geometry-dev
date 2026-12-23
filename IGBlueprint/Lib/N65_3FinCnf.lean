import IGBlueprint.Lib.N65_3FinFlk

/-!
# Node 65.3: two flanks with one boundary value

`flanks_signed`: in a half disc chart the wall `A` runs from `0` along the side `σ.opp`, and the passage `C` comes to `0` along the side `σ`. If the
field has one boundary value on both intervals, then `C` meets `A` with the height gap zero, on the side `σ` of `A`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin

/-- A passage along a side of a half disc chart. -/
structure Along (U : Window) (h : Fld U) (k r v : ℝ) (Ψ : ℂ → ℂ) (α : ℂ → ℝ) (P : Passage) (σ ς : Side) (ω : ℝ → ℝ) : Prop where
  arc : P.localArc (ω 0)
  cont : ContinuousOn ω (seg ς r)
  mono : StrictMonoOn (fun y => σ.opp.sign * ω y) (seg ς r)
  mem : ∀ y ∈ seg ς r, ω y ∈ P.I ∧ Ψ (y : ℝ) = P.pos (ω y)
  bank : ∀ y, ς.sign * y ∈ Ioo 0 r → Banked k h P (ω y)
  value : ∀ y, ς.sign * y ∈ Ioo 0 r → ∀ s > 0, Ioo (y - s) (y + s) ⊆ {x | ς.sign * x ∈ Ioo 0 r} →
      boundaryValue (coordField (hCap s) (fun z => Ψ (y + z)) (fun z => α (y + z)) (chi k) h) (Ioo (-s) s) v

variable {k r v : ℝ} {U : Window} {h : Fld U} {Ψ : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ} {P : Passage} {σ ς : Side} {ω : ℝ → ℝ}

theorem sign_sq' (ς : Side) (x : ℝ) : ς.sign * (ς.sign * x) = x := by cases ς <;> simp [Side.sign]

theorem seg_mk {x : ℝ} (hx : x ∈ Ico 0 r) : ς.sign * x ∈ seg ς r := by
  show ς.sign * (ς.sign * x) ∈ Ico 0 r; rw [sign_sq']; exact hx

theorem Cht.mono {r' : ℝ} (hT : Cht U r Ψ L α) (h0 : 0 < r') (hr : r' ≤ r) : Cht U r' Ψ L α := by
  have h1 := base_mono hr
  have h2 : halfDisk r' ⊆ halfDisk r := fun z hz => ⟨hz.1, ball_subset_ball hr hz.2⟩
  exact ⟨h0, hT.cont.mono h1, hT.inj.mono h1, hT.diff.mono h2, N27_3Fin.pairLift_mono hT.pair h1, fun z hz => hT.diag z (h2 hz), hT.maps.mono_left h2⟩

theorem Along.small {r' : ℝ} (hA : Along U h k r v Ψ α P σ ς ω) (hr : r' ≤ r) : Along U h k r' v Ψ α P σ ς ω := by
  have h1 : seg ς r' ⊆ seg ς r := fun y hy => ⟨hy.1, hy.2.trans_le hr⟩
  have h2 : ∀ y, ς.sign * y ∈ Ioo 0 r' → ς.sign * y ∈ Ioo 0 r := fun y hy => ⟨hy.1, hy.2.trans_le hr⟩
  exact ⟨hA.arc, hA.cont.mono h1, hA.mono.mono h1, fun y hy => hA.mem y (h1 hy), fun y hy => hA.bank y (h2 y hy),
    fun y hy s hs hI => hA.value y (h2 y hy) s hs fun x hx => h2 x (hI hx)⟩

/-- **The secants from the end**, for the times on one side of the end. -/
theorem Along.secant (hk : flowing k) (hT : Cht U r Ψ L α) (hA : Along U h k r v Ψ α P σ ς ω) :
    ∀ ε > 0, ∀ᶠ u in 𝓝[{u | 0 < σ.opp.sign * ς.sign * (u - ω 0)}] (ω 0), ∃ x ∈ Ioo 0 ε, P.pos u = Ψ ((ς.sign * x : ℝ) : ℂ) ∧
      P.arg (min (ω 0) u) (max (ω 0) u) = L 0 ((ς.sign * x : ℝ) : ℂ) + turn k σ v P.offset := by
  intro ε hε
  obtain ⟨d, hd, hdI, hdc, hdi, hds⟩ := hA.arc
  have h00 : (0 : ℝ) ∈ seg ς r := ⟨by simp, by simpa using hT.pos⟩
  obtain ⟨r', hr', hr1, hr2⟩ : ∃ r' > 0, r' ≤ r ∧ ∀ y ∈ seg ς r', ω y ∈ Icc (ω 0 - d) (ω 0 + d) := by
    have h1 := (hA.cont 0 h00).preimage_mem_nhdsWithin (Icc_mem_nhds (by linarith : ω 0 - d < ω 0) (by linarith : ω 0 < ω 0 + d))
    obtain ⟨e, he, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨min e r, lt_min he hT.pos, min_le_right _ _, fun y hy => h2 ⟨?_, hy.1, hy.2.trans_le (min_le_right _ _)⟩⟩
    have a1 : ς.sign * y ∈ Ico 0 (min e r) := hy
    rw [mem_ball, Real.dist_eq, sub_zero]
    have : |y| = ς.sign * y := by
      rcases le_or_gt 0 y with h0 | h0 <;> cases ς <;> simp only [Side.sign] at a1 ⊢ <;> first
        | (rw [abs_of_nonneg h0]; linarith [a1.1]) | (rw [abs_of_neg h0]; linarith [a1.1])
    rw [this]; exact a1.2.trans_le (min_le_left _ _)
  have hA' := hA.small hr1
  have hend := fun {y : ℝ} hy => flank_end hk (hT.mono hr' hr1) hA'.cont hA'.mono hA'.mem hds hr2 hA'.bank hA'.value (y := y) hy
  set m := min (r' / 2) (ε / 2) with hm
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  have hmr : m < r' := (min_le_left _ _).trans_lt (by linarith)
  have hmε : m < ε := (min_le_right _ _).trans_lt (by linarith)
  let g : ℝ → ℝ := fun x => σ.opp.sign * ς.sign * (ω (ς.sign * x) - ω 0)
  have hgc : ContinuousOn g (Icc 0 m) := continuousOn_const.mul ((hA'.cont.comp (by fun_prop) fun x hx => seg_mk ⟨hx.1, hx.2.trans_lt hmr⟩).sub
    continuousOn_const)
  have hg0 : g 0 = 0 := by simp [g]
  have hgm : ∀ x ∈ Ioc 0 m, 0 < g x := fun x hx => by
    have a1 := seg_mk (ς := ς) (r := r') ⟨hx.1.le, hx.2.trans_lt hmr⟩
    have a0 := seg_mk (ς := ς) (r := r') ⟨le_rfl, hr'⟩
    rw [mul_zero] at a0
    have el : Side.left.sign = -1 := rfl
    have er : Side.right.sign = 1 := rfl
    cases hς : ς <;> rw [hς] at a1 a0 <;> simp only [g, hς, el, er] at a1 a0 ⊢
    · have h9 : σ.opp.sign * ω (-1 * x) < σ.opp.sign * ω 0 := hA'.mono (by rw [hς]; exact a1) (by rw [hς]; exact a0) (show -1 * x < 0 by linarith [hx.1])
      rw [show σ.opp.sign * -1 * (ω (-1 * x) - ω 0) = σ.opp.sign * ω 0 - σ.opp.sign * ω (-1 * x) by ring]; exact sub_pos.2 h9
    · have h9 : σ.opp.sign * ω 0 < σ.opp.sign * ω (1 * x) := hA'.mono (by rw [hς]; exact a0) (by rw [hς]; exact a1) (show 0 < 1 * x by linarith [hx.1])
      rw [show σ.opp.sign * 1 * (ω (1 * x) - ω 0) = σ.opp.sign * ω (1 * x) - σ.opp.sign * ω 0 by ring]; exact sub_pos.2 h9
  have hsq : ∀ q : ℝ, (σ.opp.sign * ς.sign) * ((σ.opp.sign * ς.sign) * q) = q := fun q => by cases σ <;> cases ς <;> simp [Side.opp, Side.sign]
  have hev : ∀ᶠ u in 𝓝 (ω 0), σ.opp.sign * ς.sign * (u - ω 0) < g m := by
    have : ContinuousAt (fun u => σ.opp.sign * ς.sign * (u - ω 0)) (ω 0) := by fun_prop
    exact this.eventually (gt_mem_nhds (show σ.opp.sign * ς.sign * (ω 0 - ω 0) < g m by rw [sub_self, mul_zero]; exact hgm m ⟨hm0, le_rfl⟩))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hev] with u hu1 hu2
  have hu1 : 0 < σ.opp.sign * ς.sign * (u - ω 0) := hu1
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hm0.le hgc (show σ.opp.sign * ς.sign * (u - ω 0) ∈ Icc (g 0) (g m) from
    ⟨by rw [hg0]; exact hu1.le, hu2.le⟩)
  have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun e => by rw [← e, hg0] at he; exact hu1.ne he
  have hux : ω (ς.sign * x) = u := by
    have h1 := congrArg (fun q => (σ.opp.sign * ς.sign) * q) he
    simp only [g, hsq] at h1; linarith
  have hin : ς.sign * (ς.sign * x) ∈ Ioo 0 r' := by rw [sign_sq']; exact ⟨hx0, hx.2.trans_lt hmr⟩
  refine ⟨x, ⟨hx0, hx.2.trans_lt hmε⟩, ?_, ?_⟩
  · rw [← hux]; exact (hA'.mem _ ⟨hin.1.le, hin.2⟩).2.symm
  · have := hend hin
    rwa [hux] at this

/-- **The height gap of two flanks with one boundary value.** -/
theorem flanks_signed {A C : Passage} {a c : ℝ → ℝ} (hk : flowing k) (hT : Cht U r Ψ L α) (hA : Along U h k r v Ψ α A σ σ.opp a)
    (hC : Along U h k r v Ψ α C σ σ c) (ho : C.offset = A.offset)
    (hsd : ∀ f : Flattening, f.straight A (a 0) → ∃ ρ ∈ Ioc 0 r, ∀ z ∈ base ρ, 0 ≤ σ.opp.sign * (f.F (Ψ z)).im)
    (hsu : ∀ f : Flattening, f.straight A (a 0) → ∃ ρ ∈ Ioc 0 r, ∀ x ∈ Ioo 0 ρ, 0 < σ.opp.sign * (f.F (Ψ ((σ.sign * x : ℝ) : ℂ))).im) :
    A.signed C k (a 0) (c 0) σ 0 := by
  have h0 : ∀ ς, (0 : ℝ) ∈ seg ς r := fun ς => ⟨by simp, by simpa using hT.pos⟩
  have e1 := (hA.mem 0 (h0 _)).2
  have e2 := (hC.mem 0 (h0 _)).2
  have hsA := hA.secant hk hT
  have hsC := hC.secant hk hT
  have s1 : {u | 0 < σ.opp.sign * σ.opp.sign * (u - a 0)} = Ioi (a 0) := by
    ext u; cases σ <;> simp [Side.opp, Side.sign]
  have s2 : {u | 0 < σ.opp.sign * σ.sign * (u - c 0)} = Iio (c 0) := by
    ext u; cases σ <;> simp [Side.opp, Side.sign]
  rw [s1] at hsA
  rw [s2] at hsC
  have := corner_signed (k := k) (κ := turn k σ v A.offset) hT.pos hT.cont hT.pair hA.arc hC.arc (e1.symm.trans e2) (by simpa using e1)
    (fun ε hε => by
      filter_upwards [hsA ε hε, self_mem_nhdsWithin] with u ⟨x, hx, p1, p2⟩ hu
      rw [min_eq_left (le_of_lt hu), max_eq_right (le_of_lt hu)] at p2
      exact ⟨x, hx, p1, p2⟩)
    (fun ε hε => by
      filter_upwards [hsC ε hε, self_mem_nhdsWithin] with u ⟨x, hx, p1, p2⟩ hu
      rw [min_eq_right (le_of_lt hu), max_eq_left (le_of_lt hu), ho] at p2
      exact ⟨x, hx, p1, p2⟩) hsd hsu
  rwa [ho, sub_self] at this

end IGBlueprint.Lib.N65_3Fin
