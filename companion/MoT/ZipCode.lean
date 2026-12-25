import MoT.ZipDisk

/-!
# The zipper, part 3: the marked processes, the two-sided code of the figure, its shift, the backward record

Text: Section 33 (backward record; the process `Y`), Section 34 (`d_r(u)`), Section 35 (two-sided process, signed shift).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Zip

/-! ## The process of a list -/

/-- The compensated sum of the sizes in a list of jumps `(time, size, mark)`:
`lim_n (∑_{r ≤ t, l_r > 2^{-n}} l_r - t ∫_{2^{-n}}^∞ z c_p z^{-1-p} dz)`. For the list of a stable process this is the process. -/
def compPath {𝓓 : Type*} [MeasurableSpace 𝓓] (p : ℝ) (N : Measure (ℝ≥0 × ℝ × 𝓓)) (t : ℝ≥0) : ℝ :=
  limUnder atTop fun n : ℕ => (∫ q in {q : ℝ≥0 × ℝ × 𝓓 | q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1}, q.2.1 ∂N) -
    t * (Lev.cStable p * ((1 / 2 : ℝ) ^ n) ^ (1 - p) / (p - 1))

/-- **The process `Y` of side `e`** (Proposition 33.2): it jumps down by the full perimeter of every disk of this side when the disk is
disconnected, and is compensated. A function of the field and the chord. -/
def netPath (γ : ℝ) (x : HField × Curve) (e : Side) (u : ℝ≥0) : ℝ := -compPath (pIdx γ) (cutList γ x e) u

/-- The disk with final root which is disconnected on side `e` at quantum natural time `u`. -/
def markAt (γ : ℝ) (x : HField × Curve) (e : Side) (u : ℝ≥0) : For.RDisk γ :=
  if H : ∃ q : Set ℂ × Sweep, IsBubble (capOf x.2) e q.1 q.2 ∧ closeNat γ x q.1 = u then
    For.RDisk.mk γ (bubbleField γ x.1 H.choose.2) else default

/-! ## Two-sided codes -/

/-- The times of the downward jumps. -/
def falls (y : ℝ → ℝ) : Set ℝ := {r | Lev.jump y r < 0}

/-- **The code of one side of the figure**: a two-sided path with downward jumps and a rooted disk for each jump. DMS: "the stable Lévy
process indexed by all of `ℝ` (which encodes this doubly forested wedge)". -/
@[ext] structure SideCode (γ : ℝ) where
  path : ℝ → ℝ
  mark : ℝ → For.RDisk γ

/-- The marked jumps as a point measure on `(time, size, disk)`. -/
def SideCode.list {γ : ℝ} (s : SideCode γ) : Measure (ℝ × ℝ × For.RDisk γ) :=
  Measure.sum fun r : falls s.path => Measure.dirac ((r : ℝ), -Lev.jump s.path r, s.mark r)

/-- The σ-algebra of the path and of the marked point measure of its jumps. -/
instance (γ : ℝ) : MeasurableSpace (SideCode γ) := MeasurableSpace.comap (fun s : SideCode γ => (s.path, s.list)) inferInstance

/-- **The signed shift of the tip** by `u`: `(Y_{u+t} - Y_u)_t`, "translate all jump times, keeping every mark". -/
def SideCode.shift {γ : ℝ} (u : ℝ) (s : SideCode γ) : SideCode γ := ⟨fun t => s.path (u + t) - s.path u, fun t => s.mark (u + t)⟩

/-- The code of the whole figure: both sides. -/
abbrev Code (γ : ℝ) : Type := Side → SideCode γ

def Code.shift {γ : ℝ} (u : ℝ) (s : Code γ) : Code γ := fun e => (s e).shift u

/-- `Y_t = Y_t` for `t ≥ 0`, `Y_t = X^-_{(-t)-}` for `t < 0`, with all marks. `F` is the forest which hangs on the real bank of side `e`,
with "the placement for the direction back from the tip, opposite to that of the forest on the side facing the other surface". -/
def sideCode (γ : ℝ) (x : HField × Curve) (e : Side) (F : For.Forest γ e.opp) : SideCode γ where
  path t := if 0 ≤ t then netPath γ x e t.toNNReal else Function.leftLim F.path (-t).toNNReal
  mark t := if 0 ≤ t then markAt γ x e t.toNNReal else F.disk (-t).toNNReal

/-- **The code of the figure** DMS 1.10: `x` is the upper surface with its chord, `F` the two forests below the real line. -/
def codeOf (γ : ℝ) (x : HField × Curve) (F : (e : Side) → For.Forest γ e.opp) : Code γ := fun e => sideCode γ x e (F e)

/-- The forest below the real line which a code contains: `X^-_v = Y_{(-v)-}`, right continuous in `v`. -/
def lower {γ : ℝ} (s : Code γ) (e : Side) : For.Forest γ e.opp where
  path v := Function.leftLim (s e).path (-(v : ℝ))
  disk v := if v ∈ Lev.jumps (fun v : ℝ≥0 => Function.leftLim (s e).path (-(v : ℝ))) then (s e).mark (-(v : ℝ)) else default
  off _ hv := ite_eq_right hv

/-- **The figure**: the setting with two further forested lines, independent of everything, along the two real banks. Text, Section 35:
"On each side independently add an independent forested line along the original real bank by its full length coordinate." -/
structure Full (γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → HField) (c : Ω → Curve)
    (F : (e : Side) → Ω → For.Forest γ e.opp) : Prop where
  prob : IsProbabilityMeasure P
  law : HasLawOn P (fun ω => ((h ω, c ω), F .left ω, F .right ω))
    (((thickField γ (topW γ)).prod (adjLaw (ctr γ) 0 0)).prod ((For.forestLaw γ Side.left.opp).prod (For.forestLaw γ Side.right.opp)))

/-- `d_r(u) = (inf_{u ≤ v < r} Y_v - Y_r)⁺`; "the interval convention omits the final jump". -/
def realLen (y : ℝ → ℝ) (r u : ℝ) : ℝ := max (sInf (y '' Ico u r) - y r) 0

/-! ## Reading a segment of a forest backwards (Section 33) -/

section Records
variable {𝓓 : Type*} [MeasurableSpace 𝓓]

/-- The jumps on the line segment `[x, x+a]`. -/
def segJumps (X : ℝ≥0 → ℝ) (x a : ℝ) : Set ℝ≥0 := {r | r ∈ Lev.jumps X ∧ r ∈ Ioo (Lev.lineTime X x) (Lev.lineTime X (x + a))}

/-- The duration `τ_{x+a} - τ_x`. -/
def segDur (X : ℝ≥0 → ℝ) (x a : ℝ) : ℝ≥0 := Lev.lineTime X (x + a) - Lev.lineTime X x

/-- The *forward record*: duration, and all jumps at first encounter, relative to `τ_x`, with sizes and marks. -/
def fwdRec (X : ℝ≥0 → ℝ) (D : ℝ≥0 → 𝓓) (x a : ℝ) : ℝ≥0 × Measure (ℝ≥0 × ℝ × 𝓓) :=
  (segDur X x a, Measure.sum fun r : segJumps X x a => Measure.dirac ((r : ℝ≥0) - Lev.lineTime X x, Lev.jump X r, D r))

/-- The *backward record*: same duration, sizes and marks; the time of the jump `r` is `τ_{x+a} - τ_r(0)`. -/
def backRec (X : ℝ≥0 → ℝ) (D : ℝ≥0 → 𝓓) (x a : ℝ) : ℝ≥0 × Measure (ℝ≥0 × ℝ × 𝓓) :=
  (segDur X x a, Measure.sum fun r : segJumps X x a =>
    Measure.dirac (Lev.lineTime X (x + a) - Lev.circleTime X r 0, Lev.jump X r, D r))

end Records

/-! ## Tests -/

theorem SideCode.shift_shift {γ : ℝ} (u v : ℝ) (s : SideCode γ) : (s.shift u).shift v = s.shift (u + v) := by
  ext t
  · simp only [shift]; rw [add_assoc]; ring
  · simp only [shift, add_assoc]

theorem SideCode.shift_zero {γ : ℝ} {s : SideCode γ} (h : s.path 0 = 0) : s.shift 0 = s := by
  ext t <;> simp [shift, h]

/-- Shifting back restores the code: "translating back restores the same marked functions". -/
theorem SideCode.shift_neg {γ : ℝ} (u : ℝ) {s : SideCode γ} (h : s.path 0 = 0) : (s.shift (-u)).shift u = s := by
  rw [shift_shift, neg_add_cancel, shift_zero h]

theorem leftLim_leftLim {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (v : ℝ≥0) {g : ℝ → ℝ}
    (hg : ∀ t < 0, g t = Function.leftLim f (-t).toNNReal) : Function.leftLim g (-(v : ℝ)) = f v := by
  refine leftLim_eq_of_tendsto (Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hf.1 v) (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun {t} ht hd => ?_⟩
  have ht' : t < -(v : ℝ) := ht
  have h0 : t < 0 := ht'.trans_le (by simp)
  set s : ℝ≥0 := (-t).toNNReal with hs
  have hsr : (s : ℝ) = -t := Real.coe_toNNReal _ (by linarith)
  have hvs : v < s := by rw [← NNReal.coe_lt_coe, hsr]; linarith
  rw [hg t h0]
  have hmem : ∀ w ∈ Ioo v s, f w ∈ Metric.closedBall (f v) (ε / 2) := fun w hw => by
    refine (h (x := w) hw.1 ?_).le
    rw [NNReal.dist_eq, abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 hw.1))]
    rw [Real.dist_eq, abs_of_neg (by linarith)] at hd
    have := NNReal.coe_lt_coe.2 hw.2
    linarith
  obtain ⟨l, hl⟩ := hf.2 s
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨v, hvs⟩
  rw [leftLim_eq_of_tendsto hl]
  have : l ∈ Metric.closedBall (f v) (ε / 2) :=
    Metric.isClosed_closedBall.mem_of_tendsto hl (Filter.mem_of_superset (Ioo_mem_nhdsLT hvs) hmem)
  exact (Metric.mem_closedBall.1 this).trans_lt (by linarith)

/-- **Test.** The code contains the added forests. -/
theorem lower_codeOf (γ : ℝ) (x : HField × Curve) (F : (e : Side) → For.Forest γ e.opp) (e : Side) (hF : IsCadlag (F e).path) :
    lower (codeOf γ x F) e = F e := by
  have hg : ∀ t < 0, (codeOf γ x F e).path t = Function.leftLim (F e).path (-t).toNNReal := fun t ht => ite_eq_right (not_le.2 ht)
  have hp : (fun v : ℝ≥0 => Function.leftLim (codeOf γ x F e).path (-(v : ℝ))) = (F e).path :=
    funext fun v => leftLim_leftLim hF v hg
  have hd : (lower (codeOf γ x F) e).disk = (F e).disk := by
    funext v
    show (if v ∈ Lev.jumps (fun v : ℝ≥0 => Function.leftLim (codeOf γ x F e).path (-(v : ℝ))) then _ else _) = _
    rw [hp]
    split_ifs with hv
    · have h0 : (0 : ℝ≥0) < v := by
        refine pos_iff_ne_zero.2 fun h => ?_
        subst h
        have : 0 < (F e).path 0 - Function.leftLim (F e).path 0 := hv
        rw [leftLim_eq_of_eq_bot _ (by simp)] at this
        simp at this
      have : ¬ (0 : ℝ) ≤ -(v : ℝ) := by simpa using h0
      show (if (0 : ℝ) ≤ -(v : ℝ) then _ else _) = _
      rw [ite_eq_right this, neg_neg, Real.toNNReal_coe]
    · exact ((F e).off v hv).symm
  revert hd
  generalize hL : lower (codeOf γ x F) e = L
  have hpL : L.path = (F e).path := by rw [← hL]; exact hp
  revert hpL
  cases L; cases (F e)
  intro h1 h2
  cases h1; cases h2; rfl

theorem Full.setting {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}
    {F : (e : Side) → Ω → For.Forest γ e.opp} (H : Full γ P h c F) : Setting γ P h c := by
  refine ⟨H.prob, measurable_fst.comp_aemeasurable H.law.1, ?_⟩
  have h1 := AEMeasurable.map_map_of_aemeasurable (measurable_fst.aemeasurable (μ := P.map _)) H.law.1
  rw [H.law.2, Measure.map_fst_prod, measure_univ, one_smul] at h1
  exact h1.symm

theorem realLen_nonneg (y : ℝ → ℝ) (r u : ℝ) : 0 ≤ realLen y r u := le_max_right _ _

end MoT.Zip
