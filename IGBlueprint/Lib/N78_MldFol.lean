import IGBlueprint.Lib.N78_MldTxt
import IGBlueprint.Lib.N78_MomTop
import IGBlueprint.Lib.N79_1FedMrgLin

/-!
# Node 78.1, `BeginStep`: lines with a common arc go on together

`Runs q w h A s`: near the time `s` the curve `A` is a piece of a disc ray (in the half-plane) or of a boundary line (at a real point). `follow`: two simple curves which
run in this way and have a common arc go on together until one of them ends. `ae_line`: the lines of the field from rational points run in this way.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mld

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc IGBlueprint.Lib.N78_Mom
open IGBlueprint.Lib.N79_1Pos (discRay subarc_eq part_time time_in)
open IGBlueprint.Lib.N79_1Cov (discOut)
open IGBlueprint.Lib.N79_1Nest (NoBranch)

variable {q : ℝ} {w : Word} {h : HField}

/-- The local structure of a line at a time. -/
def Runs (q : ℝ) (w : Word) (h : HField) (A : Curve) (s : ℝ) : Prop :=
  (A.run s ∈ half ∧ OnRay q h A s) ∨ ((∃ y : ℝ, A.run s = realPt y) ∧ OnLine q w h A s)

/-- What is used of the pieces. -/
structure Apart (q : ℝ) (w : Word) (h : HField) : Prop where
  rays : ∀ d d' : ℂ × ℂ × ℚ × ℚ × ℚ, OkDisc d → OkDisc d' →
    ∀ u v u' v' : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 ≤ u' → u' < v' → v' ≤ 1 →
      ((discRay q d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 h).part u v).Simple →
        ((discRay q d'.1 d'.2.1 d'.2.2.1 d'.2.2.2.1 d'.2.2.2.2 h).part u' v').Simple →
          NoBranch ((discRay q d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 h).part u v)
            ((discRay q d'.1 d'.2.1 d'.2.2.1 d'.2.2.2.1 d'.2.2.2.2 h).part u' v')
  lines : ∀ (x x' : ℚ) (S S' : Set Sph),
    (((N7_1H.stepsOf q w).line q x 0 h).through S).Simple → (((N7_1H.stepsOf q w).line q x' 0 h).through S').Simple →
      NoBranch (((N7_1H.stepsOf q w).line q x 0 h).through S) (((N7_1H.stepsOf q w).line q x' 0 h).through S')
  simple : ∀ x : ℚ, ((N7_1H.stepsOf q w).word q x 0).ready → ((N7_1H.stepsOf q w).line q x 0 h).Simple

theorem ae_apart (hq : flowing q) : ∀ᵐ h ∂w.field q, Apart q w h := by
  filter_upwards [ae_rays_apart (w := w) hq, ae_lines_apart (w := w) hq, ae_lines_simple (w := w) hq] with h a b c using ⟨a, b, c⟩

/-- The pieces as curves. -/
def pcs (q : ℝ) (w : Word) (h : HField) : ((ℂ × ℂ × ℚ × ℚ × ℚ) × ℝ × ℝ) ⊕ (ℚ × ℝ) → Curve
  | .inl d => (discRay q d.1.1 d.1.2.1 d.1.2.2.1 d.1.2.2.2.1 d.1.2.2.2.2 h).part d.2.1 d.2.2
  | .inr d => ((N7_1H.stepsOf q w).line q d.1 0 h).through (discOut d.1 d.2)

/-- Which piece may be used at which point. -/
def okp : Sph → ((ℂ × ℂ × ℚ × ℚ × ℚ) × ℝ × ℝ) ⊕ (ℚ × ℝ) → Prop
  | x, .inl d => x ∈ half ∧ OkDisc d.1 ∧ 0 ≤ d.2.1 ∧ d.2.1 < d.2.2 ∧ d.2.2 ≤ 1
  | x, .inr _ => ∃ y : ℝ, x = realPt y

theorem not_both {x : Sph} (h : x ∈ half) (h' : ∃ y : ℝ, x = realPt y) : False := by
  obtain ⟨v, hv, rfl⟩ := h
  obtain ⟨y, hy⟩ := h'
  have h1 : 0 < v.im := hv
  rw [OnePoint.coe_injective hy, Complex.ofReal_im] at h1
  exact lt_irrefl _ h1

/-- A piece at a time of a part of a simple curve. -/
theorem piece_at {A : Curve} (hA : A.Simple) (hP : Apart q w h) {a a' : ℝ} (ha : 0 ≤ a) (haa : a < a') (ha' : a' ≤ 1) (hR : ∀ s ∈ Ioo a a', Runs q w h A s) :
    ∀ s ∈ Ioo (0:ℝ) 1, ∃ i x y, 0 ≤ x ∧ x < s ∧ s < y ∧ y ≤ 1 ∧ okp ((A.part a a').run s) i ∧ (pcs q w h i).Simple ∧ ((A.part a a').part x y).subarc (pcs q w h i) := by
  intro s hs
  have hB : (A.part a a').Simple := N4_5B.simple_part hA ha haa ha'
  obtain ⟨k, k0, k1, kc, km, kr, -⟩ := part_time hA ha haa ha'
  have maa : a ∈ Icc a a' := ⟨le_rfl, haa.le⟩
  have ma' : a' ∈ Icc a a' := ⟨haa.le, le_rfl⟩
  -- the time on the long curve
  obtain ⟨t, ht, rfl⟩ : s ∈ k '' Icc a a' := by
    rw [kc.image_Icc_of_monotoneOn haa.le km.monotoneOn, k0, k1]; exact ⟨hs.1.le, hs.2.le⟩
  have hta : a < t := lt_of_le_of_ne ht.1 fun e => hs.1.ne (by rw [← e, k0])
  have hta' : t < a' := lt_of_le_of_ne ht.2 fun e => hs.2.ne (by rw [e, k1])
  obtain ⟨σ, hσ, eσ, hloc⟩ := time_in hB hA (a := 0) (b := 1) (t := k t) le_rfl hs.1 hs.2 le_rfl
    (by rw [N1_1.part_zero_one]; exact ⟨a, ⟨ha, haa.le.trans ha'⟩, a', ⟨haa.le, ha'⟩, rfl⟩)
  have hσt : σ = t := hA ⟨hσ.1.le, hσ.2.le⟩ ⟨ha.trans ht.1, ht.2.trans ha'⟩ (by rw [eσ, kr t ht])
  subst hσt
  have hrun : (A.part a a').run (k σ) = A.run σ := kr σ ht
  rw [hrun]
  rcases hR σ ⟨hta, hta'⟩ with ⟨h1, d, hd, x, y, l1, l2, l3, l4, l5⟩ | ⟨h1, x', r, hr, hd, x, y, l1, l2, l3, l4, l5⟩
  · obtain ⟨u, v, m1, m2, m3, m4⟩ := subarc_eq hA l1 (l2.trans l3) l4 l5
    obtain ⟨x₁, y₁, n1, n2, n3, n4, n5⟩ := hloc x y l1 l2 l3 l4
    refine ⟨.inl (d, u, v), x₁, y₁, n1, n2, n3, n4, ⟨h1, hd, m1, m2, m3⟩, ?_, ?_⟩
    · show ((discRay q d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 h).part u v).Simple
      rw [m4]; exact N4_5B.simple_part hA l1 (l2.trans l3) l4
    · show Curve.subarc _ ((discRay q d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 h).part u v)
      rw [m4]; exact n5
  · obtain ⟨x₁, y₁, n1, n2, n3, n4, n5⟩ := hloc x y l1 l2 l3 l4
    exact ⟨.inr (x', r), x₁, y₁, n1, n2, n3, n4, h1, through_simple hA (hP.simple x' hd) l1 (l2.trans l3) l4 l5, N63_1Fin.subarc_trans n5 l5⟩

/-- **Two lines with a common arc go on together until one of them ends.** -/
theorem follow {A B : Curve} (hA : A.Simple) (hB : B.Simple) (hP : Apart q w h) {a a' b b' : ℝ} (ha : 0 ≤ a) (haa : a < a') (ha' : a' ≤ 1)
    (hb : 0 ≤ b) (hbb : b < b') (hb' : b' ≤ 1) (hRA : ∀ s ∈ Ioo a a', Runs q w h A s) (hRB : ∀ s ∈ Ioo b b', Runs q w h B s)
    (h0 : A.run a = B.run b) (harc : ∃ u ∈ Ioc a a', ∃ v ∈ Ioc b b', A.run '' Icc a u = B.run '' Icc b v) :
    (∃ v ∈ Ioc b b', A.run '' Icc a a' = B.run '' Icc b v ∧ A.run a' = B.run v) ∨ ∃ u ∈ Ioc a a', A.run '' Icc a u = B.run '' Icc b b' ∧ A.run u = B.run b' := by
  have sA : (A.part a a').Simple := N4_5B.simple_part hA ha haa ha'
  have sB : (B.part b b').Simple := N4_5B.simple_part hB hb hbb hb'
  obtain ⟨k, k0, k1, kc, km, kr, ki⟩ := part_time hA ha haa ha'
  obtain ⟨l, l0, l1, lc, lm, lr, li⟩ := part_time hB hb hbb hb'
  have maa : a ∈ Icc a a' := ⟨le_rfl, haa.le⟩
  have ma' : a' ∈ Icc a a' := ⟨haa.le, le_rfl⟩
  have mbb : b ∈ Icc b b' := ⟨le_rfl, hbb.le⟩
  have mb' : b' ∈ Icc b b' := ⟨hbb.le, le_rfl⟩
  have e0 : (A.part a a').run 0 = (B.part b b').run 0 := by
    have h1 := kr a maa
    have h2 := lr b mbb
    rw [k0] at h1; rw [l0] at h2
    rw [h1, h2, h0]
  have key : ∀ {A B : Curve} {a a' b b' : ℝ}, 0 ≤ a → a < a' → a' ≤ 1 → 0 ≤ b → b < b' → b' ≤ 1 → B.Simple → (A.part a a').Prefix (B.part b b') →
      ∃ v ∈ Ioc b b', A.run '' Icc a a' = B.run '' Icc b v ∧ A.run a' = B.run v ∨ A.run a' = A.run a := by
    intro A B a a' b b' ha haa ha' hb hbb hb' hB ⟨t, ht, e⟩
    obtain ⟨l, l0, l1, lc, lm, lr, li⟩ := part_time hB hb hbb hb'
    have mbb : b ∈ Icc b b' := ⟨le_rfl, hbb.le⟩
    obtain ⟨v, hv, rfl⟩ : t ∈ l '' Icc b b' := by rw [lc.image_Icc_of_monotoneOn hbb.le lm.monotoneOn, l0, l1]; exact ht
    have e1 : A.run a' = B.run v := by
      rw [← N47_3Fin.run_part_one A a a', ← e, N47_3Fin.run_part_one, lr v hv]
    have e2 : A.run a = B.run b := by
      rw [← N47_3Fin.run_part_zero A a a', ← e, N47_3Fin.run_part_zero, ← l0, lr b mbb]
    rcases hv.1.eq_or_lt with h1 | h1
    · exact ⟨b', ⟨hbb, le_rfl⟩, Or.inr (by rw [e1, e2, h1])⟩
    · refine ⟨v, ⟨h1, hv.2⟩, Or.inl ⟨?_, e1⟩⟩
      rw [← N15_1.trace_part A ha haa.le ha', ← e, N15_1.trace_part _ le_rfl ht.1 ht.2, ← l0, li b mbb v hv hv.1]
  have hne : A.run a' ≠ A.run a := fun e => haa.ne' (hA ⟨ha.trans haa.le, ha'⟩ ⟨ha, haa.le.trans ha'⟩ e)
  have hne' : B.run b' ≠ B.run b := fun e => hbb.ne' (hB ⟨hb.trans hbb.le, hb'⟩ ⟨hb, hbb.le.trans hb'⟩ e)
  rcases N79_1Nest.nested_of_pieces (pcs q w h) okp sA sB e0 (by
      obtain ⟨u, hu, v, hv, e⟩ := harc
      have mu : u ∈ Icc a a' := ⟨hu.1.le, hu.2⟩
      have mv : v ∈ Icc b b' := ⟨hv.1.le, hv.2⟩
      refine ⟨k u, ⟨k0 ▸ km maa mu hu.1, k1 ▸ km.monotoneOn mu ma' hu.2⟩, l v, ⟨l0 ▸ lm mbb mv hv.1, l1 ▸ lm.monotoneOn mv mb' hv.2⟩, ?_⟩
      have e1 := ki a maa u mu hu.1.le
      have e2 := li b mbb v mv hv.1.le
      rw [k0] at e1; rw [l0] at e2
      rw [e1, e2, e]) (piece_at hA hP ha haa ha' hRA) (piece_at hB hP hb hbb hb' hRB) (by
      rintro x (⟨d, u, v⟩ | ⟨y, r⟩) (⟨d', u', v'⟩ | ⟨y', r'⟩) h1 h2 h3 h4
      · exact hP.rays d d' h1.2.1 h2.2.1 u v u' v' h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2 h3 h4
      · exact (not_both h1.1 h2).elim
      · exact (not_both h2.1 h1).elim
      · exact hP.lines y y' _ _ h3 h4) with hp | hp
  · obtain ⟨v, hv, h1 | h1⟩ := key ha haa ha' hb hbb hb' hB hp
    · exact Or.inl ⟨v, hv, h1⟩
    · exact absurd h1 hne
  · obtain ⟨u, hu, h1 | h1⟩ := key hb hbb hb' ha haa ha' hA hp
    · exact Or.inr ⟨u, hu, h1.1.symm, h1.2.symm⟩
    · exact absurd h1 hne'

/-- **The lines from rational points.** -/
theorem ae_line (hq : flowing q) : ∀ᵐ h ∂w.field q, ∀ x : ℚ, ((N7_1H.stepsOf q w).word q x 0).ready →
    ((N7_1H.stepsOf q w).line q x 0 h).Simple ∧ (∀ s ∈ Ico (0:ℝ) 1, ((N7_1H.stepsOf q w).line q x 0 h).run s ≠ pole) ∧
      ∀ s ∈ Ioo (0:ℝ) 1, Runs q w h ((N7_1H.stepsOf q w).line q x 0 h) s := by
  simp only [ae_all_iff]
  intro x hr
  have hb : (N7_1H.stepsOf q w).valid := N7_1H.stepsOf_valid _ _
  obtain ⟨z, hz, hzr⟩ := N79_1Clo.exists_rat_dense hWin N43_1Fin.half_greenian.1.1
  have h1 := N79_1Edm.ae_inner hq hb hr hz
  have h2 := N79_1Cov.coverHalf q hq _ hb x 0 hr
  have h3 := N79_1Clo.markHalf q hq _ hb x 0 hr
  have h4 := N79_1Clo.line_geom hq hb hr
  have h5 := N79_1FedMrg.ae_turns hq hb hr
  rw [law_eq] at h1 h2 h3 h4 h5
  filter_upwards [h1, h2, h3, h4, h5] with h a1 a2 a3 a4 ⟨S, a5⟩
  have a1' := a1 a4.1
  rw [zero_mul, N21_2Fin.shift_zero] at a1'
  refine ⟨a4.1, a5.finite, fun s hs => ?_⟩
  have hp := a5.finite s ⟨hs.1.le, hs.2⟩
  rcases half_or_real (a4.2.2 (mem_image_of_mem _ ⟨hs.1.le, hs.2.le⟩)) hp with hsH | ⟨y, hy⟩
  · refine Or.inl ⟨hsH, ?_⟩
    obtain ⟨v, hv, ev⟩ := hsH
    obtain ⟨i, c, δ, η, ε, k1, k2, k3, k4, k5, x, y, l1, l2, l3, l4, l5⟩ := a1' s hs H QuantumZipper.isOpen_H subset_rfl v hv ev.symm
    exact ⟨(c, z i, δ, η, ε), ⟨k1, hzr i, k2, k3, k4, k5⟩, x, y, l1, l2, l3, l4, l5⟩
  · obtain ⟨x', -, k2, a, b, l1, l2, l3, l4, l5⟩ := a2.2 s hs y hy (a3 s hs y hy) 1 one_pos
    exact Or.inr ⟨⟨y, hy⟩, x', 1, one_pos, k2, a, b, l1, l2, l3, l4, l5⟩

end IGBlueprint.Lib.N78_Mld
