import IGBlueprint.Lib.N63_4FinEst
import IGBlueprint.Lib.N63_3FinJArc

/-!
# Node 63.3: the step `JointStep`

`tjt_host`: the text of 62.6 in a clean host. **`Hos.joint`**: a plane ray follows the completion at a later return to the landing point: near the joint the
completion is a piece of a boundary line (62.6), and the line goes on along one ray at the wall. **`jointStep`**: the step `JointStep`, from the repaired
25.6 (regular landing).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N63_6Fin (cpy)
open IGBlueprint (jointGraph)

/-- The text of 62.6 for one arrival. -/
def Tjt (a : Arrival) : Prop := a.regularHit → N62_6Fin.throughCopies N43_3Fin.flip jointGraph a

theorem tjt_ae (G : N62_6Fin.Goal62_6) {K : ℝ} (hK : narrow K) {u : ℂ} (hu : u ∈ H) (s : Side) : ∀ᵐ g ∂Word.bare.field K, Tjt (Au K u s g) := by
  have h := (G K hK).2 .bare (IGBlueprint.Lib.N63_4Fin.bare_returnRange hK) u hu (s.θ + π) (ang_mem s)
  filter_upwards [h] with g h1 using h1

/-- **The text of 62.6 in a clean host.** -/
theorem tjt_host (I : Inp) (G : N62_6Fin.Goal62_6) {u : ℂ} (hu : u ∈ H) : Every fun d => ∀ s, Tjt (arr d u s) := by
  intro K z L R hK hR
  have h : ∀ᵐ g ∂Word.bare.field K, ∀ s, Tjt (Au K u s g) := ae_all_iff.2 fun s => tjt_ae G hK hu s
  have h2 := N63_1Fin.up_ae I.h343 I.h344 hK (Ψ := fun g => ∀ s, Tjt (Au K u s g)) h hR
  filter_upwards [h2] with x H i j hc s
  exact H i j hc s

/-- **A plane ray follows the completion at a joint.** -/
theorem Hos.joint {S : Set Sample} {d : Host} {u : ℂ} {s : Side} (h : Hos S d u s) (L : Lns S d)
    (T : N62_6Fin.throughCopies N43_3Fin.flip jointGraph (arr d u s)) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ (arr d u s).turns) :
    Follows d s (zr (arr d u s)) (j + 1) := by
  have hK := h.ctx.hK
  have hP := per_pos hK
  have hlm := lam_pos hK
  have R := h.rep
  set a := arr d u s with ha
  have hak : a.k = dual d.K := rfl
  -- the landing point is on the other side
  obtain ⟨e, he⟩ : ∃ e, a.chosen = e.opp := ⟨a.chosen.opp, by cases a.chosen <;> rfl⟩
  have hs : a.chosen.sign = -e.sign := by rw [he]; exact N63_1Fin.sign_opp e
  have hx : 0 < e.sign * a.x := by
    rcases lt_or_gt_of_ne (mul_ne_zero (sign_ne e) h.skp.xz) with h2 | h2
    · have h3 : a.turns = 0 := (h.lan.idx (by rw [← ha, hs]; linarith)).2
      omega
    · exact h2
  obtain ⟨⟨b1, b2⟩, b3, b4, -⟩ := T j h1 hj
  obtain ⟨y, ⟨y1, -⟩, -, y3⟩ := b4 1 one_pos
  -- the angle of the line
  set n : ℤ := a.chosen.select (-((a.turns - j : ℕ) : ℤ)) ((a.turns - j : ℕ) : ℤ) with hn
  have hns : (n : ℝ) = a.chosen.sign * ((a.turns - j : ℕ) : ℝ) := by
    rw [hn]; cases a.chosen <;> simp [Side.select, Side.sign]
  have hsq := sgn_mul a.chosen
  have hang : a.cornerShift a.chosen - a.chosen.sign * (j * period a.k) = n * period a.k := by
    have h2 : a.chosen.sign * a.cornerShift a.chosen - j * period a.k = ((a.turns - j : ℕ) : ℝ) * period a.k := b3
    rw [hns]
    linear_combination a.chosen.sign * h2 - a.cornerShift a.chosen * hsq
  have hD : a.c + (a.cornerShift a.chosen - a.chosen.sign * (j * period a.k)) = lhv d.K s e n := by
    rw [hang, show a.c = _ from arr_c hK s e d.g hx]; rfl
  have hwt : a.forwardWeight a.chosen - j * period a.k / lam a.k = e.opp.sign * lhv d.K s e n / lam (dual d.K) - 1 := by
    rw [← hD, ← he, ← hak]
    have hlm' : lam a.k ≠ 0 := hlm.ne'
    unfold Arrival.forwardWeight
    field_simp
    linear_combination (j * period a.k) * hsq
  rw [hwt] at b1 b2
  have hl1 : -lam (dual d.K) < e.opp.sign * lhv d.K s e n := by
    have h2 : -1 < e.opp.sign * lhv d.K s e n / lam (dual d.K) := by linarith
    have := (lt_div_iff₀ hlm).1 h2; linarith
  have hl2 : e.opp.sign * lhv d.K s e n < lam (dual d.K) := by
    have h2 : e.opp.sign * lhv d.K s e n / lam (dual d.K) < 1 := by
      have h3 : avoid a.k = dual d.K / 2 - 2 := rfl
      have := h.flow.2
      linarith
    have := (div_lt_iff₀ hlm).1 h2; linarith
  -- the probe is a boundary line
  set c := lnc d.K y (s.θ + n * (2 * π)) d.g with hc
  have hchi : chi (dual d.K) ≠ 0 := fun h2 => hP.ne' (by unfold period; rw [h2, mul_zero])
  have hpr : N62_6Fin.probe a a.chosen (j * period a.k) y = c.map (translate ((y : ℝ) : ℂ)) := by
    show (Word.bare.outerSteps d.K).line (dual d.K) y (a.θ + (a.cornerShift a.chosen - a.chosen.sign * (j * period a.k)) / chi (dual d.K)) (centeredOut (dual d.K) d.g) = _
    rw [hang]
    have h2 : a.θ + n * period a.k / chi (dual d.K) = s.θ + n * (2 * π) := by
      have h3 : a.θ = s.θ + π - π := rfl
      have h4 : period a.k = 2 * π * chi (dual d.K) := rfl
      rw [h3, h4, mul_div_assoc, mul_div_assoc, div_self hchi]; ring
    rw [h2]; rfl
  rw [hpr, map_arc01] at y3
  obtain ⟨-, t, ht, v, hv, hsub⟩ := y3
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have q1 : N62_7Fin.copy N43_3Fin.flip jointGraph a (i + 1 - 1) = arc (zr a) (i + 1) (i + 2) := cpy_arc R (by omega)
  have q2 : N62_7Fin.copy N43_3Fin.flip jointGraph a (i + 1) = arc (zr a) (i + 2) (i + 3) := by
    refine (cpy_arc R hj).trans ?_
    push_cast; congr 1 <;> ring
  rw [q1, q2] at hsub
  have hle : (i : ℝ) + 1 ≤ a.turns := by exact_mod_cast hj
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hsb : Icc (i + 1 : ℝ) (i + 3) ⊆ Icc 0 (ze a) := Icc_subset_Icc (by linarith) (by unfold ze; linarith)
  obtain ⟨X, HX⟩ := L.str s y n (lnw_legal hK s e n (by rw [he, N63_1Fin.sign_opp] at y1; nlinarith) hl1 hl2)
  have hinj : InjOn c.run (Ico 0 1) := by rw [hc, ← HX.path]; exact HX.good.inj
  obtain ⟨T₀, hT₀, T₁, hT₁, p, q, φ, hp, hq, A⟩ := joint_agr (f := zr a) (g := fun t => translate ((y : ℝ) : ℂ) (c.run t)) (by linarith) (by linarith)
    (R.cont.mono hsb) (h.mov.part (by linarith) (by unfold ze; linarith)) ((N5_2.continuous_translate _).comp (N17_2Window.continuous_run c)).continuousOn
    (trn_mov hinj _) ht hv hsub
  -- the time of the joint on the line
  have hm : (i + 2 : ℝ) = ((i + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hm] at hT₀ hT₁
  set m : ℝ := ((i + 1 : ℕ) : ℝ) + 1 with hmd
  set r := φ m with hr
  have h01 := hT₀.trans hT₁
  have m0 : m ∈ Icc T₀ T₁ := ⟨hT₀.le, hT₁.le⟩
  have r0 : p < r := by rw [← A.lo]; exact A.mono ⟨le_rfl, h01.le⟩ m0 hT₀
  have r1 : r < q := by rw [← A.hi]; exact A.mono m0 ⟨h01.le, le_rfl⟩ hT₁
  have hrx : c.run r = realPt (a.x - y) := by
    have h2 : realPt a.x = translate ((y : ℝ) : ℂ) (c.run r) := (R.joint hj).symm.trans (A.eq m m0)
    rw [← N62_6Fin.trn_back ((y : ℝ) : ℂ) (c.run r), ← h2]
    show pt (((a.x : ℝ) : ℂ) + -((y : ℝ) : ℂ)) = pt ((a.x - (y : ℝ) : ℝ) : ℂ)
    push_cast; rfl
  have A' : Agr (d.outC ∘ zr a) (fun t => d.outC (translate ((y : ℝ) : ℂ) (c.run t))) T₀ T₁ p q φ :=
    ⟨A.cont, A.mono, A.lo, A.hi, fun t ht => congrArg d.outC (A.eq t ht)⟩
  have hin : Inc (d.outC ∘ zr a) (fun t => d.outC (translate ((y : ℝ) : ℂ) (c.run t))) m r := by
    have h2 := A'.part (r := T₀) (s := m) le_rfl hT₁.le
    exact ⟨T₀, hT₀, _, φ, h2⟩
  have hout : Out (d.outC ∘ zr a) (fun t => d.outC (translate ((y : ℝ) : ℂ) (c.run t))) m r := by
    have h2 := A'.part (r := m) (s := T₁) hT₀.le le_rfl
    exact ⟨T₁, hT₁, _, φ, h2⟩
  rintro l w ⟨-, hI⟩
  exact hout.trans (lin_out h L hx y (by rw [← he]; exact y1) n hl1 hl2 ⟨hp.trans_lt r0, r1.trans_le hq⟩ hrx (hin.symm.trans hI))

/-- **The step `JointStep`**, from the repaired 25.6 (regular landing). -/
theorem jointStep (R25 : N43_2Fin.R25.Repaired25_6) : JointStep := by
  intro I G u hu
  obtain ⟨S, hS⟩ := hos_car R25 I hu
  exact every_mono (every_and hS (tjt_host I G hu)) fun d _ H s j h1 hj => (H.1.1 s).joint H.1.2 (H.2 s (H.1.1 s).lan.hit) h1 hj

end IGBlueprint.Lib.N63_3Fin
