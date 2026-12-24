import IGBlueprint.S72ConeData

/-!
# Node 72.0, the source ray: definitions, and why `0 < r` has to be asked

`sourceMean`, `SourceVersion`, `sourceRay` are repeated word for word from `Lib/N72_0Rep.lean`, and `sourceSeed` from the shared main
(`S72ConeData.lean`; our frozen `S72Cone.lean` still has the older sign `p.b` of the pole). `ConeProfile` with `c`, `C`, `circular`,
`good` is the same in both.

`p.good` bounds the partial sums of the word from below by `-2` and from above by `c + 2`; this gives `-4 < c` only. For `c ≤ -2`,
that is `r ≤ 0`, the seed has the weight `ρ ≤ -2`, so it is not a seed of a flow line (`good_not_seed` is a profile with `K = 6`,
`c = -5/2`, `r = -λ/2`). Then no law of a maximal ray is known, `maximal` is an unspecified value, and for `r = 0` a turn of the ray does
not move the field at all, so the sheet is not a function of the field. `seed_good_iff`: the smallest correction is `0 < p.r`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0FinSrc

/-- `ConeProfile.sourceSeed` of the shared main. -/
def sourceSeed (p : ConeProfile) : Seed :=
  ⟨dual p.K,p.r/lam (dual p.K)-2,-p.b⟩

/-- Mean of the regular part of `H`, which is minus the stored disk field. -/
def sourceMean (p : ConeProfile) (z : ℂ) := -p.circular.harmonic p.K p.C z

/-- A measurable version of the ray of angle `θ` from the singular point, in the disk itself,
with the absolute heights and the actual singularity `sourceSeed`. -/
def SourceVersion (p : ConeProfile) (θ : ℝ) (F : DiskField → Ray) :=
  Measurable F ∧
    RaySample (.proper dWin (sourceMean p)) (sourceSeed p) (gffLaw dWin (sourceMean p)) 0 θ id F

def sourceRay (p : ConeProfile) (θ : ℝ) := Classical.epsilon (SourceVersion p θ)

/-! ### The seed -/

theorem dual_pos {K : ℝ} (hK : 4 < K) : 0 < dual K ∧ dual K < 4 := by
  unfold dual
  have h0 : 0 < K := by linarith
  exact ⟨by positivity, by rw [div_lt_iff₀ h0]; linarith⟩

theorem lam_dual_pos {K : ℝ} (hK : 4 < K) : 0 < lam (dual K) :=
  div_pos Real.pi_pos (Real.sqrt_pos.2 (dual_pos hK).1)

/-- **The seed of the source ray is one of a flow line exactly for `0 < r`.** -/
theorem seed_good_iff {p : ConeProfile} (hK : 4 < p.K) : (sourceSeed p).good ↔ 0 < p.r := by
  have hl := lam_dual_pos hK
  show (0 < dual p.K ∧ -2 < p.r/lam (dual p.K)-2) ↔ _
  constructor
  · rintro ⟨-, h⟩
    have h1 : 0 < p.r/lam (dual p.K) := by linarith
    exact (div_pos_iff_of_pos_right hl).1 h1
  · intro h
    have h1 : 0 < p.r/lam (dual p.K) := div_pos h hl
    exact ⟨(dual_pos hK).1, by linarith⟩

/-- `0 < r` says that the total weight is above `-2`. -/
theorem r_pos_iff {p : ConeProfile} (hK : 4 < p.K) : 0 < p.r ↔ -2 < p.c := by
  have hl : 0 < lam p.K := div_pos Real.pi_pos (Real.sqrt_pos.2 (by linarith))
  show _ ↔ -2 < p.r/lam p.K-2
  rw [← div_pos_iff_of_pos_right hl]
  constructor <;> intro h <;> linarith

/-- The hypothesis of 72.0 and 72.1 gives it. -/
theorem r_pos_of_a₀ {p : ConeProfile} (hK : 4 < p.K) (h : p.a₀ ≤ p.r) : 0 < p.r := by
  refine lt_of_lt_of_le ?_ h
  have h0 : 0 < dual p.K := (dual_pos hK).1
  have h1 : dual p.K < 4 := (dual_pos hK).2
  have h2 : 0 < Real.sqrt (dual p.K) := Real.sqrt_pos.2 h0
  have h3 : Real.sqrt (dual p.K) < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp]
    exact Real.sqrt_lt_sqrt h0.le h1
  have h4 : 0 < chi (dual p.K) := by
    show 0 < 2/Real.sqrt (dual p.K)-Real.sqrt (dual p.K)/2
    have : 1 < 2 / Real.sqrt (dual p.K) := by rw [lt_div_iff₀ h2]; linarith
    linarith
  have hp := Real.pi_pos
  show 0 < 2*π*chi (dual p.K)/2
  positivity

/-- A good profile with total weight `-5/2`: one mark of weight `-1` on each side of the opening and weight `-1/2` at the closing. -/
def short : ConeProfile := ⟨6,-(1/2)*lam 6,0,⟨[(0,-1)],[(0,-1)]⟩,π⟩

theorem short_good : short.good ∧ short.c = -5/2 := by
  have hl : 0 < lam 6 := div_pos Real.pi_pos (Real.sqrt_pos.2 (by norm_num))
  have hc : short.c = -5/2 := by
    show -(1/2)*lam 6/lam 6-2 = _
    rw [mul_div_assoc, div_self hl.ne']; norm_num
  have ht (s : Side) : short.word.total s = -1 := by
    cases s <;> show ∑ i : Fin 1, _ = _ <;> simp [short, Word.atSide, Side.select]
  have hw : short.circular = ⟨0,[(0,-1,0),(π,-1/2,0),(fullTurn,-1,0)]⟩ := by
    unfold ConeProfile.circular
    rw [hc, ht, ht]
    simp [short]; norm_num
  have hp := Real.pi_pos
  refine ⟨⟨by show (4:ℝ) < 6; norm_num, hp, by show π < 2*π; linarith, ?_, ?_, ?_, ?_⟩, hc⟩
  · exact ⟨fun i j _ => by rw [Subsingleton.elim (α := Fin 1) i j], fun i => by
      rw [Subsingleton.elim (α := Fin 1) i 0]; exact le_rfl,
      fun i j _ => by rw [Subsingleton.elim (α := Fin 1) i j], fun i => by
      rw [Subsingleton.elim (α := Fin 1) i 0]; exact le_rfl⟩
  · rintro s x ⟨b, hb⟩
    have : x = 0 := by cases s <;> simp [short, Word.atSide, Side.select] at hb <;> exact hb.1
    subst this
    refine ⟨by show -(2*π) < 0; linarith, by show 0 < 2*π; linarith, ?_⟩
    cases s
    · show π < 2*π+0; linarith
    · exact hp
  · rw [hw]
    have g0 : (CircleWord.mk 0 [(0,-1,0),(π,-1/2,0),(fullTurn,-1,0)]).gap (0 : Fin 3) = 0 := by
      show (0:ℝ)+2*π*((0:ℤ):ℝ)-0 = 0; simp
    have g1 : (CircleWord.mk 0 [(0,-1,0),(π,-1/2,0),(fullTurn,-1,0)]).gap (1 : Fin 3) = π := by
      show π+2*π*((0:ℤ):ℝ)-0 = π; simp
    have g2 : (CircleWord.mk 0 [(0,-1,0),(π,-1/2,0),(fullTurn,-1,0)]).gap (2 : Fin 3) = 2*π := by
      show fullTurn+2*π*((0:ℤ):ℝ)-0 = 2*π; simp [fullTurn]
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · change Fin 3 at i j
      fin_cases i <;> fin_cases j <;> first
        | exact le_rfl
        | exact absurd hij (by decide)
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; rw [g0, g1]; linarith)
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; rw [g0, g2]; linarith)
        | (simp only [Fin.mk_one, Fin.reduceFinMk]; rw [g1, g2]; linarith)
    · change Fin 3 at i
      fin_cases i <;> simp only [Fin.mk_one, Fin.reduceFinMk]
      · rw [g0]; constructor <;> linarith
      · rw [g1]; constructor <;> linarith
      · rw [g2]; constructor <;> linarith
  · intro s t ht0
    have : short.word.cum s t = -1 := by
      cases s <;> show ∑ i : Fin 1, _ = _ <;>
        simp [short, Word.atSide, Side.select, ht0]
    rw [this, hc]; constructor <;> norm_num

/-- **`p.good` does not give a seed of a flow line.** -/
theorem good_not_seed : ∃ p : ConeProfile, p.good ∧ ¬(sourceSeed p).good := by
  refine ⟨short, short_good.1, fun h => ?_⟩
  have hK : 4 < short.K := short_good.1.1
  have h1 := (r_pos_iff hK).1 ((seed_good_iff hK).1 h)
  rw [short_good.2] at h1
  norm_num at h1

end IGBlueprint.Lib.N72_0FinSrc
