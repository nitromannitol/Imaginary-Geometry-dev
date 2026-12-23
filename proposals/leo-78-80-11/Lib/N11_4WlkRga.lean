import IGBlueprint.Lib.N11_4RgaFin
import IGBlueprint.Lib.N11_4RdgDefs
import IGBlueprint.Lib.N11_4CupPart
import IGBlueprint.Lib.S2_N11_4FrCTop
import IGBlueprint.Lib.N11_4WlkChd
import IGBlueprint.Lib.N11_4WlkFrC

/-!
# Node 11.4, the redrawn chord: the gate with uniform constants (`GateStepU`)

The facts of the redrawn chart which `N11_4RgaFin.uniform_gate` uses. The path from the point over `F (1, 0)` to `∞` is the
segment `1 ≤ re ≤ r₀`, `im = 0` of the box; no point of `seg ℓ` lies over the part `-1 < re < 9/2`, `|im| < 8/5` of the box.

Copy of `N11_4Rga` for a walk, written by `scratch/F114K/go2.py`: `Fit J` for `Fit J`, `Chd` for `x.OK J .redraw`, the level `6L`
for `5L`; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Wlk.Rga

open IGBlueprint.Lib.N11_4Rga

open Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg
open IGBlueprint.Lib.N14_1FinTrcInn (ins)

/-- The preimage of a connected set over which the map is one to one is connected. -/
theorem conn_pre {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {f : X → Y} {A : Set X} (hA : IsCompact A)
    (hf : ContinuousOn f A) {C : Set Y} (hC : IsPreconnected C) (hCA : C ⊆ f '' A)
    (h1 : ∀ x ∈ A, ∀ y ∈ A, f x ∈ C → f y = f x → y = x) : IsPreconnected (A ∩ f ⁻¹' C) := by
  refine isPreconnected_closed_iff.2 fun u v hu hv hs ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩ => ?_
  have hcl : ∀ w : Set X, IsClosed w → IsClosed (f '' (A ∩ w)) := fun w hw =>
    ((hA.inter_right hw).image_of_continuousOn (hf.mono inter_subset_left)).isClosed
  obtain ⟨c, hc, ⟨p, hp, e⟩, ⟨q, hq, e'⟩⟩ := isPreconnected_closed_iff.1 hC _ _ (hcl u hu) (hcl v hv) (fun c hc => by
    obtain ⟨p, hp, rfl⟩ := hCA hc
    rcases hs ⟨hp, hc⟩ with k | k
    · exact Or.inl ⟨p, ⟨hp, k⟩, rfl⟩
    · exact Or.inr ⟨p, ⟨hp, k⟩, rfl⟩) ⟨f x, hx.2, x, ⟨hx.1, hxu⟩, rfl⟩ ⟨f y, hy.2, y, ⟨hy.1, hyv⟩, rfl⟩
  have h2 : q = p := h1 p hp.1 q hq.1 (e ▸ hc) (e'.trans e.symm)
  exact ⟨p, ⟨hp.1, show f p ∈ C from e ▸ hc⟩, hp.2, h2 ▸ hq.2⟩

theorem closure_half_compact : IsCompact (closure half) := isClosed_closure.isCompact

/-- All marks of the chart lie beyond the first parts of the flanks. -/
theorem marks_far' {J : Junction} {r : Side → ℝ} {r₀ ε : ℝ} {K₁ U : Set Sph} {k : Key} {a : ChordData} {b ℓ : Side → ℝ}
    (C : RedrawChart J r r₀ K₁ ε k U a b ℓ) (s : Side) (m : ℝ) (hm : m ∈ a.w.marks) (hs : 0 < s.sign * m) : ℓ s ≤ |m| := by
  have h0 : m ≠ 0 := by
    rintro rfl
    simp at hs
  by_contra hlt
  refine notMem_marks h0 (fun t p hp e => ?_) hm
  rw [C.word t] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact h0 e.symm
  have hb : 0 < b t := C.pos t
  have hs' : 0 < s.sign * (t.sign * b t) := by rwa [← e] at hs
  have ht : s = t := by
    cases s <;> cases t <;> simp [Side.sign] at hs' ⊢ <;> linarith
  subst ht
  refine hlt ?_
  rw [← e]
  show ℓ s ≤ |s.sign * b s|
  have h1 : |s.sign * b s| = b s := by
    cases s <;> simp [Side.sign, abs_of_pos hb]
  rw [h1]
  exact (C.short s).2.le

/-- **R5**: the gate, with constants which do not depend on the key. -/
theorem gateStepG : GateStepG := by
  intro J hJ r₀ K₁ U₀ S D hS5 r ε
  have hE := N11_4Wlk.box_valid hJ
  have hr0 := D.range
  have hr1 := hr0.1
  have hr2 := hr0.2
  have hpoint : (J.box .free).F.point = J.e.turn (pt 0) := by
    have h := (hJ.box).side
    show (J.mid J.i).endAt.turn (pt 0) = _
    rw [h]
  set E := (J.box .free).F.box with hEd
  -- the sets of the target
  set G : Set ℂ := {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} with hG
  set O : Set ℂ := {z : ℂ | z.re ∈ Ioo (-1) (9 / 2) ∧ |z.im| < 8 / 5} with hO
  set B : Set ℂ := {z : ℂ | z.re ∈ Icc 1 r₀ ∧ z.im = 0} with hB
  have hrect : ∀ x : ℝ, IsOpen {z : ℂ | z.re ∈ Ioo (-1) x ∧ |z.im| < 8 / 5} := fun x =>
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_lt continuous_im.abs continuous_const)
  have hins : ∀ x : ℝ, x ≤ 9 / 2 → {z : ℂ | z.re ∈ Ioo (-1) x ∧ |z.im| < 8 / 5} ⊆ ins := fun x hx z hz => by
    have h1 := abs_lt.1 hz.2
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith, by linarith⟩
  have hOo : IsOpen (E.F '' O) := N11_4FrC.box_sub_open hE (hrect _) (hins _ le_rfl)
  have hGo : IsOpen (E.F '' G) := N11_4FrC.box_sub_open hE (hrect _) (hins _ (by linarith))
  have hBf : B ⊆ EndBox.frame := fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by rw [hz.2]; norm_num⟩
  have hBc : IsCompact B := by
    have e : B = Icc 1 r₀ ×ℂ {0} := by ext z; simp [hB, mem_reProdIm]
    rw [e]
    exact isCompact_Icc.reProdIm isCompact_singleton
  have hBconv : IsPreconnected B := by
    have e : B = (fun x : ℝ => (x : ℂ)) '' Icc 1 r₀ := by
      ext z
      constructor
      · exact fun hz => ⟨z.re, hz.1, Complex.ext (ofReal_re _) (by rw [ofReal_im, hz.2])⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨by simpa using hx, ofReal_im x⟩
    rw [e]
    exact isPreconnected_Icc.image _ continuous_ofReal.continuousOn
  have hEBc : IsCompact (E.F '' B) := hBc.image_of_continuousOn (hE.1.mono hBf)
  have hBO : B ⊆ O := fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by rw [hz.2]; norm_num⟩
  have h1G : (⟨1, 0⟩ : ℂ) ∈ G := ⟨⟨by norm_num, by show (1 : ℝ) < r₀; linarith⟩, by norm_num⟩
  have h1B : (⟨1, 0⟩ : ℂ) ∈ B := ⟨⟨le_rfl, by show (1 : ℝ) ≤ r₀; linarith⟩, rfl⟩
  obtain ⟨P, hPi, hP⟩ : E.F ⟨1, 0⟩ ∈ half := hE.2.2 ⟨_, hBf h1B, rfl⟩
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact lt_irrefl (0 : ℝ) hPi
  obtain ⟨σ, hσ, hball⟩ := Metric.isOpen_iff.1 (hGo.preimage OnePoint.continuous_coe) P (by
    show pt P ∈ E.F '' G
    rw [show pt P = E.F ⟨1, 0⟩ from hP]
    exact ⟨_, h1G, rfl⟩)
  have h5 : IsClosed (off6 J K₁) := D.closed.union (isOpen_near _ _).isClosed_compl
  have hS5' : Disjoint S (off6 J K₁) := disjoint_left.2 fun p hp h => h.elim (disjoint_left.1 D.hull_off hp) fun k => k (hS5 hp)
  obtain ⟨δ, H, hδ, hH, main⟩ := uniform_gate D.hull.isClosed h5 hS5' hEBc.isClosed hOo (image_mono hBO) hσ hP0
  refine ⟨δ, H, hδ, hH, fun k U a b ℓ R C => ?_⟩
  -- the chart
  have hd := C.good
  have hreg : a.f '' half = U := C.region
  have hcont := hd.2.1.2
  have hpcl : pole ∈ closure half := N17_2Chart.pole_mem
  have h0seg : pt 0 ∈ seg ℓ := ⟨0, ⟨by have := (C.short .left).1; linarith, (C.short .right).1⟩, by simp [realPt]⟩
  have h0 : a.f (pt 0) = J.e.turn (pt 0) := (show a.f (pt 0) = _ from C.launch).trans hpoint
  have hpolev : a.f pole = E.F ⟨r₀, 0⟩ := (show a.f pole = _ from C.goal).trans D.launch
  have hwallp : a.f pole ∈ E.F '' {z : ℂ | z.re = r₀ ∧ |z.im| < 8 / 5} := by
    rw [hpolev]; exact ⟨_, ⟨rfl, by norm_num⟩, rfl⟩
  have huniU : ∀ x ∈ closure half, ∀ y ∈ closure half, a.f x ∈ U → a.f y = a.f x → y = x := by
    intro x hx y hy hxU e
    obtain ⟨v, hv, ev⟩ := hreg.symm ▸ hxU
    rw [C.inj v (Or.inl hv) x hx ev.symm]
    exact C.inj v (Or.inl hv) y hy (e.trans ev.symm)
  obtain ⟨_, ⟨z, hz, rfl⟩, hzP⟩ : E.F ⟨1, 0⟩ ∈ a.f '' half := by rw [hreg]; exact R.inner ⟨_, h1G, rfl⟩
  have hzcl : pt z ∈ closure half := subset_closure ⟨z, hz, rfl⟩
  have hF : Facts S (off6 J K₁) (E.F '' B) (E.F '' O) P σ a ℓ z := by
    refine ⟨hd, hz, hzP.trans hP.symm, ?_, ?_, ?_, C.rest, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      rw [hreg]
      exact R.inner (hball hy)
    · obtain ⟨Z, hZS, hZc, hZ0, hZ1, hZU⟩ := R.join
      have huni : ∀ x ∈ closure half, ∀ y ∈ closure half, a.f x ∈ Z → a.f y = a.f x → y = x := by
        intro x hx y hy hxZ e
        by_cases hx0 : a.f x = J.e.turn (pt 0)
        · rw [C.inj _ (Or.inr h0seg) x hx (hx0.trans h0.symm)]
          exact C.inj _ (Or.inr h0seg) y hy ((e.trans hx0).trans h0.symm)
        · exact huniU x hx y hy (hZU ⟨hxZ, hx0⟩) e
      refine ⟨closure half ∩ a.f ⁻¹' Z, conn_pre closure_half_compact hcont hZc.isPreconnected (fun c hc => ?_) huni,
        inter_subset_left, ⟨mem_cl le_rfl, show a.f (pt 0) ∈ Z by rw [h0]; exact hZ0⟩,
        ⟨hzcl, show a.f (pt z) ∈ Z by rw [hzP]; exact hZ1⟩, ?_⟩
      · by_cases hc0 : c = J.e.turn (pt 0)
        · exact ⟨pt 0, mem_cl le_rfl, h0.trans hc0.symm⟩
        · obtain ⟨v, hv, ev⟩ := hreg.symm ▸ hZU ⟨hc, hc0⟩
          exact ⟨v, subset_closure hv, ev⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact hZS hp.2
    · have hcase : ∀ c ∈ E.F '' B, c ∈ U ∨ c = a.f pole := by
        rintro _ ⟨w, hw, rfl⟩
        rcases hw.1.2.lt_or_eq with k | k
        · exact Or.inl (R.inner ⟨w, ⟨⟨by linarith [hw.1.1], k⟩, by rw [hw.2]; norm_num⟩, rfl⟩)
        · refine Or.inr ?_
          rw [hpolev, show w = ⟨r₀, 0⟩ from Complex.ext k hw.2]
      have huni : ∀ x ∈ closure half, ∀ y ∈ closure half, a.f x ∈ E.F '' B → a.f y = a.f x → y = x := by
        intro x hx y hy hxB e
        rcases hcase _ hxB with k | k
        · exact huniU x hx y hy k e
        · rw [C.wall_inj pole hpcl x hx hwallp k]
          exact C.wall_inj pole hpcl y hy hwallp (e.trans k)
      refine ⟨closure half ∩ a.f ⁻¹' (E.F '' B), conn_pre closure_half_compact hcont (hBconv.image _ (hE.1.mono hBf)) (fun c hc => ?_) huni,
        inter_subset_left, ⟨hpcl, show a.f pole ∈ E.F '' B by rw [hpolev]; exact ⟨_, ⟨⟨by show (1 : ℝ) ≤ r₀; linarith, le_rfl⟩, rfl⟩, rfl⟩⟩,
        ⟨hzcl, show a.f (pt z) ∈ E.F '' B by rw [hzP]; exact ⟨_, h1B, rfl⟩⟩, ?_⟩
      · rcases hcase c hc with k | rfl
        · obtain ⟨v, hv, ev⟩ := hreg.symm ▸ k
          exact ⟨v, subset_closure hv, ev⟩
        · exact ⟨pole, hpcl, rfl⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact hp.2
    · rintro u hu ⟨w, hw, e⟩
      by_cases k : w.re < r₀
      · have hU : a.f u ∈ U := e ▸ R.inner ⟨w, ⟨⟨hw.1.1, k⟩, hw.2⟩, rfl⟩
        obtain ⟨v, hv, ev⟩ := hreg.symm ▸ hU
        obtain ⟨x, -, rfl⟩ := hu
        have h7 := C.inj v (Or.inl hv) (realPt x) (realPt_cl x) ev.symm
        exact realPt_not_half x (h7 ▸ hv)
      · have hK : a.f u ∈ K₁ := e ▸ D.block ⟨w, ⟨⟨not_lt.1 k, hw.1.2.le⟩, hw.2.le⟩, rfl⟩
        obtain ⟨x, hx, rfl⟩ := hu
        rcases lt_trichotomy x 0 with h | h | h
        · refine (C.shore .left x (by show 0 < (-1 : ℝ) * x; linarith) ?_).2.2.1 hK
          rw [abs_of_neg h]; linarith [hx.1]
        · have h8 : realPt x = pt 0 := by rw [h]; simp [realPt]
          rw [h8, h0] at hK
          exact disjoint_left.1 D.hull_off D.base hK
        · refine (C.shore .right x (by show 0 < (1 : ℝ) * x; linarith) ?_).2.2.1 hK
          rw [abs_of_pos h]; exact hx.2
    · rintro x hx0 ⟨x', hx, e⟩ hm
      obtain rfl : x' = x := ofReal_injective (OnePoint.coe_injective e)
      rcases lt_or_gt_of_ne hx0 with h | h
      · have h1 := marks_far' C .left x' hm (show 0 < (-1 : ℝ) * x' by linarith)
        rw [abs_of_neg h] at h1
        linarith [hx.1]
      · have h1 := marks_far' C .right x' hm (show 0 < (1 : ℝ) * x' by linarith)
        rw [abs_of_pos h] at h1
        linarith [hx.2]
  obtain ⟨core, gate, g1, g2, g3, g4, g5, g6, g7⟩ := main a ℓ z hF
  exact ⟨core, gate, g1, ⟨g2, g3, g4, g5, g6⟩, g7⟩

end IGBlueprint.Lib.N11_4Wlk.Rga
