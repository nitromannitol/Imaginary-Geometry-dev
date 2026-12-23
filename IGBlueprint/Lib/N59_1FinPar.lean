import IGBlueprint.Lib.N59_1FinArc
import IGBlueprint.Lib.N62_4SuffixMap

/-!
# Node 59.1: parameters of mapped curves

`path_param`: an injective path with values on a simple curve runs along this curve with an increasing parameter. `param_part`: the
pieces of the two curves then agree. `map_param`: the case of the image of a curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N59_1Fin

variable {A B X : Curve} {a b : ℝ}

/-- **The parameter of an injective path on a simple curve.** -/
theorem path_param (hA : A.Simple) {γ : unitInterval → Sph} (hγ : Continuous γ) (hi : Function.Injective γ)
    (hr : ∀ s, γ s ∈ A.trace) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) (h0 : γ 0 = A.run a)
    (h1 : γ 1 = A.run b) :
    ∃ φ : unitInterval → unitInterval, StrictMono φ ∧ Continuous φ ∧ (φ 0 : ℝ) = a ∧ (φ 1 : ℝ) = b ∧ ∀ s, A.run (φ s) = γ s := by
  have hAr := N7_1C.injective_rep hA
  have hex : ∀ s : unitInterval, ∃ w : unitInterval, A.rep w = γ s := fun s => by
    have h := hr s
    rw [N7_1C.trace_eq_range] at h
    exact h
  choose φ hφ using hex
  have hqe : Topology.IsClosedEmbedding A.rep := A.rep.continuous.isClosedEmbedding hAr
  have hφc : Continuous φ := by
    rw [hqe.isEmbedding.continuous_iff, show A.rep ∘ φ = γ from funext hφ]
    exact hγ
  have hφi : Function.Injective φ := fun x y hxy => hi (by rw [← hφ x, ← hφ y, hxy])
  have e0 : φ 0 = ⟨a, ha⟩ := hAr (by rw [hφ, h0]; exact N1_2.run_eq_rep A ⟨a, ha⟩)
  have e1 : φ 1 = ⟨b, hb⟩ := hAr (by rw [hφ, h1]; exact N1_2.run_eq_rep A ⟨b, hb⟩)
  exact ⟨φ, Continuous.strictMono_of_inj_boundedOrder hφc (by change φ 0 ≤ φ 1; rw [e0, e1]; exact hab) hφi, hφc, congrArg Subtype.val e0,
    congrArg Subtype.val e1, fun s => by rw [N1_2.run_eq_rep A (φ s), hφ]⟩

/-- The parameter as a function on the interval. -/
structure Param (A : Curve) (γ : ℝ → Sph) (φ : ℝ → ℝ) (a b : ℝ) : Prop where
  mono : StrictMonoOn φ (Icc 0 1)
  cont : ContinuousOn φ (Icc 0 1)
  zero : φ 0 = a
  one : φ 1 = b
  run : ∀ s ∈ Icc (0 : ℝ) 1, A.run (φ s) = γ s

theorem Param.maps {γ : ℝ → Sph} {φ : ℝ → ℝ} (h : Param A γ φ a b) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    φ '' Icc x y = Icc (φ x) (φ y) := by
  have hs : Icc x y ⊆ Icc 0 1 := Icc_subset_Icc hx hy
  apply Subset.antisymm
  · rintro _ ⟨s, hs', rfl⟩
    exact ⟨h.mono.monotoneOn ⟨hx, hxy.trans hy⟩ (hs hs') hs'.1, h.mono.monotoneOn (hs hs') ⟨hx.trans hxy, hy⟩ hs'.2⟩
  · exact intermediate_value_Icc hxy (h.cont.mono hs)

theorem Param.image {γ : ℝ → Sph} {φ : ℝ → ℝ} (h : Param A γ φ a b) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    γ '' Icc x y = A.run '' Icc (φ x) (φ y) := by
  rw [← h.maps hx hxy hy, image_image]
  exact image_congr fun s hs => (h.run s ⟨hx.trans hs.1, hs.2.trans hy⟩).symm

theorem Param.surj {γ : ℝ → Sph} {φ : ℝ → ℝ} (h : Param A γ φ a b) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ s ∈ Icc (0 : ℝ) 1, φ s = t := by
  have := h.maps le_rfl zero_le_one le_rfl
  rw [h.zero, h.one] at this
  rw [← this] at ht
  exact ht

theorem exists_param (hA : A.Simple) {γ : ℝ → Sph} (hγ : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
    (hr : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ A.trace) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) (h0 : γ 0 = A.run a)
    (h1 : γ 1 = A.run b) : ∃ φ, Param A γ φ a b := by
  obtain ⟨φ, h2, h3, h4, h5, h6⟩ := path_param hA (γ := fun s => γ s) hγ.domRestrict (fun x y h => Subtype.ext (hi x.2 y.2 h))
    (fun s => hr s s.2) ha hb hab h0 h1
  have he : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), projIcc 0 1 zero_le_one s = ⟨s, hs⟩ := fun s hs => projIcc_of_mem _ hs
  refine ⟨fun s => φ (projIcc 0 1 zero_le_one s), fun x hx y hy hxy => ?_, ?_, ?_, ?_, fun s hs => ?_⟩
  · simp only [he x hx, he y hy]; exact h2 hxy
  · exact (continuous_subtype_val.comp (h3.comp continuous_projIcc)).continuousOn
  · simp only [he 0 ⟨le_rfl, zero_le_one⟩]; exact h4
  · simp only [he 1 ⟨zero_le_one, le_rfl⟩]; exact h5
  · simp only [he s hs]; exact h6 ⟨s, hs⟩

/-- **The parameter of a piece.** -/
theorem part_param (hA : A.Simple) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ φ, Param A (A.part a b).run φ a b := by
  refine exists_param hA (N17_2Window.continuous_run _).continuousOn (arc_simple hA ha hab hb) (fun s hs => ?_)
    ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ hab.le (N47_3Fin.run_part_zero ..) (N47_3Fin.run_part_one ..)
  have h : (A.part a b).run s ∈ (A.part a b).trace := mem_image_of_mem _ hs
  rw [N47_3Fin.trace_part A ha hab.le hb] at h
  exact image_mono (Icc_subset_Icc ha hb) h

/-- **The parameter of the image of a curve.** -/
theorem map_param (hA : A.Simple) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {F : SphereMap} (hc : ContinuousOn F X.trace)
    (hi : InjOn F X.trace) (hX : X.Simple) (h : X.map F = A.part a b) : ∃ φ, Param A (fun s => F (X.run s)) φ a b := by
  have hm : MapsTo X.run (Icc 0 1) X.trace := fun s hs => mem_image_of_mem _ hs
  have ht : (X.map F).trace = F '' X.trace := N4_1.trace_map_compact (N4_1.isCompact_trace X) subset_rfl hc
  have hcF : ContinuousOn (fun s => F (X.run s)) (Icc 0 1) := hc.comp (N17_2Window.continuous_run X).continuousOn hm
  have e : ∀ s ∈ Icc (0 : ℝ) 1, F (X.run s) ∈ A.run '' Icc a b := fun s hs => by
    rw [← N47_3Fin.trace_part A ha hab.le hb, ← h, ht]
    exact mem_image_of_mem _ (hm hs)
  have h0 : (X.map F).run 0 = F (X.run 0) := by
    show (X.map F).start = _
    rw [N17_2Chart.map_eq (N4_1.isCompact_trace X) subset_rfl hc, N4_3Rep.start_ofRaw, N17_2Chart.comp_apply]
    exact congrArg F (N17_2Chart.run_coe X 0).symm
  have h1 : (X.map F).run 1 = F (X.run 1) := by
    show (X.map F).finish = _
    rw [N17_2Chart.map_eq (N4_1.isCompact_trace X) subset_rfl hc, N4_3Rep.finish_ofRaw, N17_2Chart.comp_apply]
    exact congrArg F (N17_2Chart.run_coe X 1).symm
  refine exists_param hA hcF (fun x hx y hy hxy => hX hx hy (hi (hm hx) (hm hy) hxy))
    (fun s hs => image_mono (Icc_subset_Icc ha hb) (e s hs)) ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ hab.le ?_ ?_
  · rw [← h0, h]; exact N47_3Fin.run_part_zero ..
  · rw [← h1, h]; exact N47_3Fin.run_part_one ..

/-- Pieces of a piece are pieces of the curve. -/
theorem Param.part {C : Curve} {φ : ℝ → ℝ} (h : Param A C.run φ a b) (hA : A.Simple) (hC : C.Simple) (ha : 0 ≤ a) (hb : b ≤ 1) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) : C.part x y = A.part (φ x) (φ y) := by
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx, hxy.le.trans hy⟩
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hx.trans hxy.le, hy⟩
  refine arc_eq hC hA hx hxy hy ?_ (h.mono hx' hy' hxy) ?_ (h.run x hx').symm (h.image hx hxy.le hy)
  · rw [← h.zero] at ha
    exact ha.trans (h.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ hx' hx)
  · rw [← h.one] at hb
    exact (h.mono.monotoneOn hy' ⟨zero_le_one, le_rfl⟩ hy).trans hb

end IGBlueprint.Lib.N59_1Fin
