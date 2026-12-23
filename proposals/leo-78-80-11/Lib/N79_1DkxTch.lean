import IGBlueprint.Lib.N79_1DkxOrd
import IGBlueprint.Lib.N79_1DkxTop
import IGBlueprint.Lib.N79_1DkmTop

/-!
# Node 79.1, second line: `touchOrderB`

The second line starts between the first line and the first line moved up by one turn, and it stays between them (`strands_pair`). Where the first line comes
back to the inner edge, the second line, if it comes later to the end of that arc, goes through its corner (`through_up`, `through_down`). So it takes all late
contacts of the first line. By simplicity it takes them just before its own visit of the last point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Dkx

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1RulOrd (Graph full next start_value deck_re deck_im)
open IGBlueprint.Lib.N79_1RulSty (lev)
open IGBlueprint.Lib.N79_1Cross (ext value_pt pt_ne)
open IGBlueprint.Line2Contacts (Contacts ContactsAbove TouchOrderB)

variable {p : PairParameters} {I : AnnularCut}

/-- An initial piece, with a positive factor of the time. -/
theorem prefix_run {A B : Curve} (hA : A.Simple) (h : A.Prefix B) : ∃ a ∈ Ioc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, A.run t = B.run (a * t) := by
  obtain ⟨a, ha, e⟩ := h
  have hr : ∀ t ∈ Icc (0:ℝ) 1, A.run t = B.run (a * t) := fun t ht => by rw [← e, N48_3Fin.part_run B ha ht]
  refine ⟨a, ⟨lt_of_le_of_ne ha.1 fun h0 => ?_, ha.2⟩, hr⟩
  have h1 := hr 0 ⟨le_rfl, zero_le_one⟩
  have h2 := hr 1 ⟨zero_le_one, le_rfl⟩
  rw [← h0, zero_mul] at h1 h2
  exact zero_ne_one (hA ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (h1.trans h2.symm))

/-- Late contacts of a simple line come from points near the last one. -/
theorem late {M : ℝ} {B : Curve} {W : ℂ} (G : Graph M B W) {T tp δ : ℝ} (hT : T ∈ Ioo (0:ℝ) 1) (hd : 0 < δ) (e : ext B T = (tp : ℂ) * Complex.I) :
    ∃ η > 0, ∀ u ∈ Ioo 0 T, ∀ y : ℝ, |y - tp| < η → ext B u = (y : ℂ) * Complex.I → T - δ < u := by
  set K : Set ℂ := ext B '' Icc 0 (T - δ) with hK
  have hKc : IsClosed K := (isCompact_Icc.image G.proper.cont).isClosed
  have hn : (tp : ℂ) * Complex.I ∉ K := by
    rintro ⟨u, hu, e1⟩
    have := G.proper.inj (e1.trans e.symm)
    linarith [hu.2]
  have hc : Continuous fun y : ℝ => (y : ℂ) * Complex.I := by fun_prop
  obtain ⟨η, h1, h2⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds (hKc.isOpen_compl.mem_nhds hn))
  refine ⟨η, h1, fun u hu y hy e1 => ?_⟩
  by_contra hcon
  exact h2 (show y ∈ Metric.ball tp η by rwa [Metric.mem_ball, Real.dist_eq]) ⟨u, ⟨hu.1.le, not_lt.1 hcon⟩, e1⟩

theorem ext_run {M : ℝ} {B : Curve} {W : ℂ} (G : Graph M B W) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {z : ℂ} : B.run t = pt z ↔ ext B t = z := by
  rw [← G.pt_ext ht]
  exact ⟨fun h => OnePoint.coe_injective h, fun h => by rw [h]⟩

theorem deck_none (w : ℂ) : deck 0 w = w := by simp [deck]

theorem deck_im' (j : ℤ) (y : ℝ) : deck j ((y : ℂ) * Complex.I) = ((y + fullTurn * j : ℝ) : ℂ) * Complex.I := by
  unfold deck; push_cast; ring

/-- **The second line does not cross the first line, nor the first line moved up one turn.** -/
theorem touchOrderB (p : PairParameters) (hp : p.good) : TouchOrderB p := by
  rintro I ⟨hI, hs, -⟩
  have hL := N79_1Dkm.linesGiven hp
  have h2 : (0 : ℝ) < fullTurn := Real.two_pi_pos
  filter_upwards [strands_pair hp hL hI hs, lines_level hI (hL I hI hs)] with h hP hl A B hA hB t ht T hT
  obtain ⟨N, hN⟩ := hl false A hA
  obtain ⟨N', hN'⟩ := hl true B hB
  obtain ⟨A₁, a, hpA⟩ := hN (max N N') (le_max_left _ _)
  obtain ⟨B₁, b, hpB⟩ := hN' (max N N') (le_max_right _ _)
  have GA := a.graph hI
  have GB := b.graph hI
  obtain ⟨α, hα, rA⟩ := prefix_run hA.1 hpA
  obtain ⟨β, hβ, rB⟩ := prefix_run hB.1 hpB
  have inI : ∀ {c u : ℝ}, c ∈ Ioc (0:ℝ) 1 → u ∈ Icc (0:ℝ) 1 → c * u ∈ Icc (0:ℝ) 1 := fun hc hu =>
    ⟨mul_nonneg hc.1.le hu.1, (mul_le_of_le_one_left hu.1 hc.2).trans hu.2⟩
  have toA : ∀ u ∈ Icc (0:ℝ) 1, ∀ z, A.run u = pt z ↔ ext A₁ (α * u) = z := fun u hu z => by rw [rA u hu]; exact ext_run GA (inI hα hu)
  have toB : ∀ u ∈ Icc (0:ℝ) 1, ∀ z, B.run u = pt z ↔ ext B₁ (β * u) = z := fun u hu z => by rw [rB u hu]; exact ext_run GB (inI hβ hu)
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hTI : T ∈ Icc (0:ℝ) 1 := ⟨hT.1.le, hT.2.le⟩
  have hβT : β * T ∈ Ioo (0:ℝ) 1 := ⟨mul_pos hβ.1 hT.1, (mul_le_of_le_one_left hT.1.le hβ.2).trans_lt hT.2⟩
  -- from a visit of the long line to a visit of the short one
  have back : ∀ {tp δ : ℝ}, 0 < δ → B.run T = pt ((tp : ℂ) * Complex.I) → ∃ η > 0, ∀ u ∈ Ioo 0 (β * T), ∀ y : ℝ, |y - tp| < η →
      ext B₁ u = (y : ℂ) * Complex.I → ∃ T' ∈ Ioo (T - δ) T, B.run T' = pt ((y : ℂ) * Complex.I) := by
    intro tp δ hd e
    obtain ⟨η, h1, h3⟩ := late GB hβT (mul_pos hβ.1 hd) ((toB T hTI _).1 e)
    refine ⟨η, h1, fun u hu y hy e1 => ?_⟩
    have h4 := h3 u hu y hy e1
    have h5 : β * (u / β) = u := mul_div_cancel₀ _ hβ.1.ne'
    have h6 : u / β < T := by rw [div_lt_iff₀' hβ.1]; exact hu.2
    refine ⟨u / β, ⟨?_, h6⟩, (toB _ ⟨(div_pos hu.1 hβ.1).le, h6.le.trans hTI.2⟩ _).2 (by rw [h5]; exact e1)⟩
    rw [lt_div_iff₀' hβ.1]; linarith
  constructor
  · intro tp htp eA eB hC δ hd
    have P := hP false (max N N') A₁ B₁ a b
    obtain ⟨η, h1, h3⟩ := back hd eB
    obtain ⟨t', ht', y, hy, e1⟩ := hC (min (min δ η) (min (tp - I.force) t)) (lt_min (lt_min hd h1) (lt_min (by linarith [htp.1]) ht.1))
    have m1 : min (min δ η) (min (tp - I.force) t) ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have m2 : min (min δ η) (min (tp - I.force) t) ≤ η := (min_le_left _ _).trans (min_le_right _ _)
    have m3 : min (min δ η) (min (tp - I.force) t) ≤ tp - I.force := (min_le_right _ _).trans (min_le_left _ _)
    have m4 : min (min δ η) (min (tp - I.force) t) ≤ t := (min_le_right _ _).trans (min_le_right _ _)
    have ht'I : t' ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht'.1], ht'.2.le.trans htI.2⟩
    have q1 : (full p false 0 A₁).pos (α * t') = (y : ℂ) * Complex.I := by
      show deck 0 (ext A₁ (α * t')) = _
      rw [deck_none]; exact (toA t' ht'I _).1 e1
    have q2 : (full p false 0 A₁).pos (α * t) = (tp : ℂ) * Complex.I := by
      show deck 0 (ext A₁ (α * t)) = _
      rw [deck_none]; exact (toA t htI _).1 eA
    have q3 : (full p true 0 B₁).pos (β * T) = (tp : ℂ) * Complex.I := by
      show deck 0 (ext B₁ (β * T)) = _
      rw [deck_none]; exact (toB T hTI _).1 eB
    obtain ⟨u, hu, e2⟩ := through_up P.fst.line P.fst.tail P.snd.line P.snd.tail (t' := α * t') (mul_nonneg hα.1.le ht'I.1) (by rw [q1]; simp)
      P.start (by rw [q1, deck_im, start_value]; simp [next]; linarith [hy.1]) P.above (mul_lt_mul_of_pos_left ht'.2 hα.1) (q3.trans q2.symm)
    rw [q1] at e2
    have e3 : ext B₁ u = (y : ℂ) * Complex.I := by rw [← e2]; exact (deck_none _).symm
    obtain ⟨T', hT', e4⟩ := h3 u hu y (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]) e3
    exact ⟨T', hT', y, ⟨by linarith [hy.1], hy.2⟩, e4⟩
  · intro tp htp eA eB hC δ hd
    have P := hP true (max N N') B₁ A₁ b a
    obtain ⟨η, h1, h3⟩ := back hd eB
    obtain ⟨t', ht', y, hy, e1⟩ := hC (min (min δ η) (min (I.force - tp) t)) (lt_min (lt_min hd h1) (lt_min (by linarith [htp.2]) ht.1))
    have m1 : min (min δ η) (min (I.force - tp) t) ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have m2 : min (min δ η) (min (I.force - tp) t) ≤ η := (min_le_left _ _).trans (min_le_right _ _)
    have m3 : min (min δ η) (min (I.force - tp) t) ≤ I.force - tp := (min_le_right _ _).trans (min_le_left _ _)
    have m4 : min (min δ η) (min (I.force - tp) t) ≤ t := (min_le_right _ _).trans (min_le_right _ _)
    have ht'I : t' ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht'.1], ht'.2.le.trans htI.2⟩
    have q1 : (full p false 1 A₁).pos (α * t') = ((y + fullTurn : ℝ) : ℂ) * Complex.I := by
      show deck 1 (ext A₁ (α * t')) = _
      rw [(toA t' ht'I _).1 e1, deck_im', Int.cast_one, mul_one]
    have q2 : (full p false 1 A₁).pos (α * t) = (tp : ℂ) * Complex.I := by
      show deck 1 (ext A₁ (α * t)) = _
      rw [(toA t htI _).1 eA, deck_im', Int.cast_one, mul_one, sub_add_cancel]
    have q3 : (full p true 0 B₁).pos (β * T) = (tp : ℂ) * Complex.I := by
      show deck 0 (ext B₁ (β * T)) = _
      rw [deck_none]; exact (toB T hTI _).1 eB
    obtain ⟨u, hu, e2⟩ := through_down P.snd.line P.snd.tail P.fst.line P.fst.tail (t' := α * t') (mul_nonneg hα.1.le ht'I.1)
      (by show ((full p false 1 A₁).pos (α * t')).re = 0; rw [q1]; simp)
      P.start (by show ((full p false 1 A₁).pos (α * t')).im < _; rw [q1, deck_im, start_value]; simp; linarith [hy.2]) P.under
      (mul_lt_mul_of_pos_left ht'.2 hα.1) (q3.trans q2.symm)
    have e2 : (full p true 0 B₁).pos u = (full p false 1 A₁).pos (α * t') := e2
    rw [q1] at e2
    have e3 : ext B₁ u = ((y + fullTurn : ℝ) : ℂ) * Complex.I := by rw [← e2]; exact (deck_none _).symm
    obtain ⟨T', hT', e4⟩ := h3 u hu (y + fullTurn) (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]) e3
    exact ⟨T', hT', y + fullTurn, ⟨by linarith [hy.1], by linarith [hy.2]⟩, e4⟩

end IGBlueprint.Lib.N79_1Dkx
