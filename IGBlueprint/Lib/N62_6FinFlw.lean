import IGBlueprint.Lib.N62_6FinBal
import IGBlueprint.Lib.N65_1FinMrk
import IGBlueprint.Lib.N63_6FinIncl
import IGBlueprint.Lib.N62_7FinFac

/-!
# Node 62.6: lines from genuine points in two charts

`mvf`, `chd`: the field moved to the root of a line, with its angle, and the line seen from its root. `sample_ae`: the pair lies in a given carrier.
`follow_lk`: curves which follow each other in two charts run along each other. `chart_lines`: two fields which agree in two symmetric charts at a
real point; their lines from corresponding real points of the charts run along each other as long as they stay in the charts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N63_6Fin (Sym Follow hd lft lft_cont)
open IGBlueprint.Lib.N65_1Fin (ctr ctrT ctr_sym ctr_field)
open IGBlueprint.Lib.N62_8Fin (Carrier Goes Reads)

/-- The field at the root `x`, with the angle `φ`. -/
def mvf (k x φ : ℝ) (h : HField) : HField := pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => φ * chi k) h

/-- The line seen from its root. -/
def chd (d : Steps) (k x φ : ℝ) (h : HField) : Curve := graphPath k (d.word k x φ) (mvf k x φ h)

theorem line_chd (d : Steps) (k x φ : ℝ) (h : HField) : d.line k x φ h = (chd d k x φ h).map (translate x) := rfl

variable {k : ℝ} {d e : Steps}

/-- **The sample of a line lies in every carrier.** -/
theorem sample_ae (hk : flowing k) (hd : d.valid) {x φ : ℝ} (hw : (d.word k x φ).ready) {U : Set (Word × (Curve × HField))} (hU : Carrier k U) :
    ∀ᵐ h ∂d.law, (d.word k x φ, (chd d k x φ h, mvf k x φ h)) ∈ U := by
  have hP : IsProbabilityMeasure d.law := N42_1Fin.prob_law hk hd
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hd (x := x) (θ := φ) (N27_4Fin.gff_law hd)
  obtain ⟨h', hT, -, hA⟩ := N5_2Fin.flow_path hk.1 hF (A := fun ω => completedTrace (Γ ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  have h1 := N6_3Fin.ae_graph hk.1 (N5_2.word_ordered d k x φ) hA
  have h2 := hU.2.2 _ hw
  rw [← hA.2] at h2
  filter_upwards [h1, ae_of_ae_map hA.1 h2] with h h1 h2
  have h3 : mvf k x φ h = h' h := N27_4Fin.translate_eq (hT h)
  unfold chd
  rw [h3, h1]; exact h2

/-- Curves which follow each other in two charts run along each other. -/
theorem follow_lk {L θ L' θ' : ℂ → ℂ} (S : Sym L θ) (S' : Sym L' θ') {c V : Curve} {r : ℝ} (hr : r < 1) (h : Follow L L' c V r) {ψ : SphereMap}
    (hψ : ∀ z ∈ hd r, ψ (pt (L z)) = pt (L' z)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hin : c.run '' Icc 0 t ⊆ (fun u => pt (L u)) '' hd r) :
    ∃ t' ∈ Icc (0:ℝ) 1, Lk (ψ ∘ c.run) V.run 0 0 t t' := by
  obtain ⟨δ, d1, -, d2, t', ht', d3⟩ := h t ht hin
  have c1 : ContinuousOn (lft L) δ.trace := (lft_cont S.hol.continuousOn hr).mono d1
  have c2 : ContinuousOn (lft L') δ.trace := (lft_cont S'.hol.continuousOn hr).mono d1
  have key : ∀ p ∈ δ.trace, ψ (lft L p) = lft L' p := fun p hp => by
    obtain ⟨z, hz, rfl⟩ := d1 hp; exact hψ z hz
  have hs : ∀ p : ℝ, p ∈ Icc (0:ℝ) 1 → δ.run p ∈ δ.trace := fun p hp => ⟨p, hp, rfl⟩
  have e0 : ψ (c.run 0) = V.run 0 := by
    have a1 := congrArg Curve.start d2
    have a2 := congrArg Curve.start d3
    rw [start_map' c1, N1_1J.part_start] at a1
    rw [start_map' c2, N1_1J.part_start] at a2
    rw [← a1, ← a2]; exact key _ (hs 0 ⟨le_rfl, zero_le_one⟩)
  have e1 : ψ (c.run t) = V.run t' := by
    have a1 := congrArg Curve.finish d2
    have a2 := congrArg Curve.finish d3
    rw [finish_map' c1, N1_1J.part_finish] at a1
    rw [finish_map' c2, N1_1J.part_finish] at a2
    rw [← a1, ← a2]; exact key _ (hs 1 ⟨zero_le_one, le_rfl⟩)
  refine ⟨t', ht', ht.1, ht'.1, e0, e1, ?_⟩
  have a1 : (c.part 0 t).trace = c.run '' Icc 0 t := N15_1.trace_part c le_rfl ht.1 ht.2
  have a2 : (V.part 0 t').trace = V.run '' Icc 0 t' := N15_1.trace_part V le_rfl ht'.1 ht'.2
  rw [image_comp, ← a1, ← a2, ← d2, ← d3, trace_map' c1, trace_map' c2, image_image]
  exact image_congr key

theorem mvf_move (k x y φ : ℝ) (h : HField) : moveField hWin (y : ℂ) 0 (mvf k x φ h) = mvf k (x + y) φ h := by
  have hm : ∀ t : ℝ, MapsTo (fun z : ℂ => z + (t : ℂ)) (points hWin) (points hWin) := fun t z hz => (N27_3K4.add_mem t).2 hz
  unfold moveField mvf
  rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (by fun_prop) (fun _ _ _ _ h => add_right_cancel h) (hm x) continuousOn_const
    (by fun_prop) (fun _ _ _ _ h => add_right_cancel h) (hm y) continuousOn_const]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun z _ => ?_) fun _ _ => add_zero _
  show z + (y : ℂ) + (x : ℂ) = z + ((x + y : ℝ) : ℂ)
  push_cast; ring

theorem trn_back (a : ℂ) (p : Sph) : translate (-a) (translate a p) = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (by ring : z + a + -a = z)

theorem trn_forth (a : ℂ) (p : Sph) : translate a (translate (-a) p) = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (by ring : z + -a + a = z)

/-- A simple curve moved by a translation, with a clock. -/
theorem trn_clock {c : Curve} (hc : c.Simple) (x : ℝ) : ∃ φ : ℝ → ℝ, (∀ u ∈ Icc (0:ℝ) 1, φ u ∈ Icc (0:ℝ) 1) ∧ φ 0 = 0 ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) 1, φ u = t) ∧ (∀ u ∈ Icc (0:ℝ) 1, (c.map (translate x)).run (φ u) = translate x (c.run u)) ∧
    ∀ u ∈ Icc (0:ℝ) 1, (c.map (translate x)).run '' Icc 0 (φ u) = translate x '' (c.run '' Icc 0 u) := by
  obtain ⟨φ, h1, h2⟩ := N62_7Fin.map_clock hc (F := translate (x : ℂ)) (N5_2.continuous_translate _).continuousOn
  have h0 : φ 0 = 0 := h1.zero
  refine ⟨φ, h1.maps, h0, h1.surj, h2, fun u hu => ?_⟩
  ext p; constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨w, hw, rfl⟩ := h1.surj (show s ∈ Icc (0:ℝ) 1 from ⟨hs.1, hs.2.trans (h1.maps hu).2⟩)
    rcases le_total w u with h | h
    · exact ⟨c.run w, ⟨w, ⟨hw.1, h⟩, rfl⟩, (h2 w hw).symm⟩
    · refine ⟨c.run u, ⟨u, ⟨hu.1, le_rfl⟩, rfl⟩, ?_⟩
      rw [← h2 u hu, le_antisymm (h1.mono hu hw h) hs.2]
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hw' : w ∈ Icc (0:ℝ) 1 := ⟨hw.1, hw.2.trans hu.2⟩
    exact ⟨φ w, ⟨(h1.maps hw').1, h1.mono hw' hu hw.2⟩, h2 w hw'⟩

/-- What is used about the two charts at corresponding real points `y₀` and `x₀`. -/
structure Match (k φ y₀ x₀ : ℝ) (g h : HField) (L θ L' θ' : ℂ → ℂ) (Ψ : SphereMap) : Prop where
  sym : Sym L θ
  sym' : Sym L' θ'
  eq : coordField (hCap 1) L (fun u => (θ u).im) (chi k) (mvf k y₀ φ g) = coordField (hCap 1) L' (fun u => (θ' u).im) (chi k) (mvf k x₀ φ h)
  val : ∀ w : ℂ, 0 ≤ w.im → ‖w‖ < 1 → Ψ (pt (y₀ + L w)) = pt (x₀ + L' w)

/-- The set of samples of `N65_1Fin.exists_mark`. -/
def Marked (k : ℝ) (U : Set (Word × (Curve × HField))) : Prop :=
  Carrier k U ∧ (∀ p ∈ U, Goes p.1 p.2.1 ∧ Reads k p.1 p.2.2) ∧
    ∀ p ∈ U, ∀ q ∈ U, ∀ (L θ L' θ' : ℂ → ℂ) (c : ℝ), Sym L θ → Sym L' θ' →
      coordField (hCap 1) L (fun u => (θ u).im) (chi k) p.2.2 = coordField (hCap 1) L' (fun u => (θ' u).im) (chi k) (shift q.2.2 c) →
      (∀ u ∈ Ioo (-1:ℝ) 1, (L u).re ∉ p.1.marks → (L' u).re ∉ q.1.marks → p.1.heights k (L u).re = q.1.heights k (L' u).re + c) ∧
      (c = 0 → ∀ r ∈ Ioo (0:ℝ) 1, Follow L L' p.2.1 q.2.1 r)

variable {φ y₀ x₀ : ℝ} {g h : HField} {L θ L' θ' : ℂ → ℂ} {Ψ : SphereMap}

/-- The part of the chart around the real point `u`. -/
def near (u r : ℝ) : Set ℂ := (fun z : ℂ => (u:ℂ) + ((1 - |u| : ℝ):ℂ)*z) '' hd r

/-- **The lines from corresponding real points.** -/
theorem chart_lines {U : Set (Word × (Curve × HField))} (hU : Marked k U) (M : Match k φ y₀ x₀ g h L θ L' θ' Ψ) {b : Steps} {u : ℝ}
    (hu : u ∈ Ioo (-1:ℝ) 1) {ξ v : ℝ} (hξ : ξ = y₀ + (L u).re) (hv : v = x₀ + (L' u).re)
    (mg : (b.word k ξ φ, (chd b k ξ φ g, mvf k ξ φ g)) ∈ U) (mh : (d.word k v φ, (chd d k v φ h, mvf k v φ h)) ∈ U) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hin : (b.line k ξ φ g).run '' Icc 0 t ⊆ (fun w => pt (y₀ + L w)) '' near u r) :
    ∃ t' ∈ Icc (0:ℝ) 1, Lk (Ψ ∘ (b.line k ξ φ g).run) (d.line k v φ h).run 0 0 t t' := by
  have S := ctr_sym M.sym hu
  have S' := ctr_sym M.sym' hu
  have hf := (hU.2.2 _ mg _ mh _ _ _ _ 0 S S' (by
    rw [N25_2Pin.shift_zero]
    show coordField _ _ _ _ (mvf k ξ φ g) = coordField _ _ _ _ (mvf k v φ h)
    rw [hξ, hv, ← mvf_move, ← mvf_move, ctr_field M.sym hu, ctr_field M.sym' hu, M.eq])).2 rfl r hr
  have gc := (hU.2.1 _ mg).1
  have gV := (hU.2.1 _ mh).1
  obtain ⟨κ, k1, k2, k3, k4, k5⟩ := trn_clock gc.simple ξ
  obtain ⟨κ', l1, l2, -, l4, l5⟩ := trn_clock gV.simple v
  obtain ⟨t₁, ht₁, rfl⟩ := k3 t ht
  have eL : ∀ z ∈ hd r, (ξ : ℂ) + ctr L u z = y₀ + L ((u:ℂ) + ((1 - |u| : ℝ):ℂ)*z) := fun z _ => by
    unfold ctr; rw [hξ, M.sym.real hu]; push_cast; simp
  have eL' : ∀ z ∈ hd r, (v : ℂ) + ctr L' u z = x₀ + L' ((u:ℂ) + ((1 - |u| : ℝ):ℂ)*z) := fun z _ => by
    unfold ctr; rw [hv, M.sym'.real hu]; push_cast; simp
  have tr : ∀ (x : ℝ) (z : ℂ), translate x (pt z) = pt (x + z) := fun x z => congrArg pt (add_comm z x)
  obtain ⟨t', ht', hlk⟩ := follow_lk S S' hr.2 hf (ψ := translate (-(v:ℂ)) ∘ Ψ ∘ translate ξ) (fun z hz => by
    have h1 := N65_1Fin.gap_maps hu (N63_6Fin.hd_ball hr.2 hz)
    have h2 : 0 ≤ ((u:ℂ) + ((1 - |u| : ℝ):ℂ)*z).im := by
      rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]; exact mul_nonneg (N65_1Fin.gap_pos hu).le hz.1
    show translate (-(v:ℂ)) (Ψ (translate ξ (pt (ctr L u z)))) = _
    rw [tr, eL z hz, M.val _ h2 (mem_ball_zero_iff.1 h1), ← eL' z hz, ← tr, trn_back]) ht₁ (by
    intro p hp
    obtain ⟨_, ⟨z, hz, rfl⟩, h2⟩ := hin (show translate ξ p ∈ _ by
      show _ ∈ ((chd b k ξ φ g).map (translate ξ)).run '' _
      rw [k5 t₁ ht₁]; exact ⟨p, hp, rfl⟩)
    refine ⟨z, hz, ?_⟩
    have h3 : translate ξ p = translate ξ (pt (ctr L u z)) := by
      rw [tr, eL z hz]; exact h2.symm
    exact (N5_2L.translate_injective _ h3).symm)
  have key : ∀ p q, (translate (-(v:ℂ)) ∘ Ψ ∘ translate ξ) p = q → Ψ (translate ξ p) = translate v q := fun p q e => by
    rw [← e]; exact (trn_forth _ _).symm
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨κ' t', l1 t' ht', (k1 t₁ ht₁).1, (l1 t' ht').1, ?_, ?_, ?_⟩
  · show Ψ (((chd b k ξ φ g).map (translate ξ)).run 0) = ((chd d k v φ h).map (translate v)).run 0
    have a1 := k4 0 h0
    have a2 := l4 0 h0
    rw [k2] at a1; rw [l2] at a2
    exact (congrArg Ψ a1).trans ((key _ _ hlk.bot).trans a2.symm)
  · show Ψ (((chd b k ξ φ g).map (translate ξ)).run _) = ((chd d k v φ h).map (translate v)).run _
    rw [k4 t₁ ht₁, l4 t' ht']; exact key _ _ hlk.top
  · show (Ψ ∘ ((chd b k ξ φ g).map (translate ξ)).run) '' _ = ((chd d k v φ h).map (translate v)).run '' _
    rw [image_comp, k5 t₁ ht₁, l5 t' ht', ← hlk.image]
    ext q; constructor
    · rintro ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨s, hs, rfl⟩, (key _ _ rfl).symm⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, key _ _ rfl⟩

end IGBlueprint.Lib.N62_6Fin
