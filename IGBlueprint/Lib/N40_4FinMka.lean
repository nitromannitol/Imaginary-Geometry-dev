import IGBlueprint.Lib.N40_4FinRmk
import IGBlueprint.Lib.N40_3FinRetEnd
import IGBlueprint.Lib.N40_4FinQPln

/-!
# Node 40.4: the marks of the run are known from its past

`Mks e a m`: the words `m` of the ray `e` after the time `a` have one shape, and their gaps follow the equation of the forces.
`mks_det`: such words are determined by the word at the time `a` and the driver. `run_mks`, `run_trn`: the run has this property
almost surely after its last change, and at a change the word is turned.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N40_3Fin (gpd gpS run_ends read_null nul_eqn nul_col eqnZ colZ gpS_wd forceEq_const stop_data)
open IGBlueprint.Lib.N23_1Fin (ForceEq cot_half_le)
open IGBlueprint.Lib.N42_4Fin (snc snc_valid snc_cases)

variable {p : Seed} {K : ℝ} {u : StrictPlan} {e e' : PlaneRay} {a a' : ℝ} {m m' : ℝ → CircleWord} {W W' P Q : Angle}

theorem force_le (hP : ForceEq W P) (hQ : ForceEq W' Q) {T : ℝ≥0} (hW : ∀ r ≤ T, W r = W' r) (h0 : P 0 ≤ Q 0) {t : ℝ≥0} (ht : t ≤ T) :
    P t ≤ Q t := by
  by_contra hc
  have hcl : IsClosed {s : ℝ≥0 | P s ≤ Q s} := isClosed_le hP.cont hQ.cont
  obtain ⟨s, ⟨⟨hs0, hst⟩, hs⟩, hmax⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).inter_right hcl).exists_isGreatest ⟨0, ⟨le_rfl, zero_le⟩, h0⟩
  have h1 := intervalIntegral.integral_mono_ae_restrict (NNReal.coe_le_coe.2 hst)
    (hP.integrable s.2 t.2) (hQ.integrable s.2 t.2) (by
      filter_upwards [hP.ae_mem s.2 t.2, hQ.ae_mem s.2 t.2, ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (Measure.ae_ne volume (s : ℝ))] with r h1 h2 h3 h4
      refine cot_half_le h2 h1 (le_of_not_ge fun h5 => h4 (le_antisymm ?_ h3.1))
      have h6 : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 h3.2
      have h7 := hmax ⟨⟨zero_le, h6⟩, h5⟩
      exact Real.toNNReal_le_iff_le_coe.1 h7)
  have h2 := hP.integral s.coe_nonneg t.coe_nonneg
  have h3 := hQ.integral s.coe_nonneg t.coe_nonneg
  rw [Real.toNNReal_coe, Real.toNNReal_coe] at h2 h3
  have h4 := hW s (hst.trans ht)
  have h5 := hW t ht
  have h6 : P s ≤ Q s := hs
  exact hc (by linarith)

theorem force_same (hP : ForceEq W P) (hQ : ForceEq W' Q) {T : ℝ≥0} (hW : ∀ r ≤ T, W r = W' r) (h0 : P 0 = Q 0) {t : ℝ≥0} (ht : t ≤ T) :
    P t = Q t := (force_le hP hQ hW h0.le ht).antisymm (force_le hQ hP (fun r hr => (hW r hr).symm) h0.ge ht)

/-- The words `m` after the time `a`. -/
def Mks (e : PlaneRay) (a : ℝ) (m : ℝ → CircleWord) : Prop :=
  ∃ (S : List (ℝ × ℤ)) (Z : Fin S.length → Angle), (∀ i, ForceEq (e.inward a).W (Z i)) ∧ ∀ t : ℝ≥0,
    shape (m (a + t)) = S ∧ (m (a + t)).w = -e.U (a + t) ∧ ∀ i, gpS S (m (a + t)) i = Z i t

theorem word_ext {x y : CircleWord} {S : List (ℝ × ℤ)} (h1 : shape x = S) (h2 : shape y = S) (h3 : x.w = y.w)
    (h4 : ∀ i, gpS S x i = gpS S y i) : x = y := by
  have hl : x.data.length = y.data.length := by rw [← shape_length h1, ← shape_length h2]
  have hd : x.data = y.data := by
    refine List.ext_getElem hl fun i hi hi' => ?_
    have hS : i < S.length := by rw [shape_length h1]; exact hi
    have e1 : ∀ {z : CircleWord} (_ : shape z = S) (hz : i < z.data.length), z.data[i] = (pl z i, S[i]) := fun {z} hz hzi => by
      subst hz
      simp [pl, shape, List.getElem?_eq_getElem hzi]
    rw [e1 h1 hi, e1 h2 hi']
    have := h4 ⟨i, hS⟩
    unfold gpS at this
    rw [h3] at this
    have h5 : pl x i = pl y i := by linarith
    rw [h5]
  cases x; cases y; simp only at h3 hd; rw [h3, hd]

/-- **The words from the word at the start and the driver.** -/
theorem mks_det (h : Mks e a m) (h' : Mks e' a m') {T : ℝ} (hU : ∀ r ≤ T, e.U r = e'.U r) (h0 : m a = m' a) {r : ℝ} (har : a ≤ r) (hr : r ≤ T) :
    m r = m' r := by
  obtain ⟨S, Z, h1, h2⟩ := h
  obtain ⟨S', Z', h1', h2'⟩ := h'
  have b := h2 0
  have b' := h2' 0
  rw [NNReal.coe_zero, add_zero] at b b'
  obtain rfl : S = S' := by rw [← b.1, h0, b'.1]
  obtain ⟨t, rfl⟩ : ∃ t : ℝ≥0, r = a + t := ⟨⟨r - a, sub_nonneg.2 har⟩, by change r = a + (r - a); ring⟩
  refine word_ext (h2 t).1 (h2' t).1 (by rw [(h2 t).2.1, (h2' t).2.1, hU _ hr]) fun i => ?_
  rw [(h2 t).2.2, (h2' t).2.2]
  refine force_same (h1 i) (h1' i) (T := t) (fun s hs => ?_) (by rw [← b.2.2, ← b'.2.2, h0]) le_rfl
  show e.w a - (e.U (a + s) - e.U a) = e'.w a - (e'.U (a + s) - e'.U a)
  have hs' : (s : ℝ) ≤ t := hs
  unfold PlaneRay.w
  rw [hU a (har.trans hr), hU (a + s) (by linarith)]

theorem shape_tw (c : ℝ) (x : CircleWord) : shape (tw c x) = shape x := by unfold shape tw; simp [Function.comp_def]

theorem gpS_tw (c : ℝ) {x : CircleWord} {S : List (ℝ × ℤ)} (h : shape x = S) (i : Fin S.length) : gpS S (tw c x) i = gpS S x i := by
  have hi : i.val < x.data.length := by rw [← shape_length h]; exact i.2
  have e : pl (tw c x) i = pl x i + c := by
    unfold pl tw; simp [List.getElem?_eq_getElem hi]
  unfold gpS; rw [e]; show _ - (x.w + c) = _; ring

theorem Mks.turned (h : Mks e a m) (n : ℤ) : Mks (e.addIndex n) a fun t => tw (-(2 * π * n)) (m t) := by
  obtain ⟨S, Z, h1, h2⟩ := h
  refine ⟨S, Z, fun i => forceEq_const (h1 i) (c := 0) fun t => ?_, fun t => ?_⟩
  · show (e.addIndex n).w a - (e.U (a + t) + n * fullTurn - (e.U a + n * fullTurn)) = e.w a - (e.U (a + t) - e.U a) + 0
    rw [N26_1Fin.w_addIndex]; ring
  · obtain ⟨a1, a2, a3⟩ := h2 t
    refine ⟨(shape_tw _ _).trans a1, ?_, fun i => (gpS_tw _ a1 i).trans (a3 i)⟩
    show (m (a + t)).w + -(2 * π * n) = -(e.U (a + t) + n * fullTurn)
    rw [a2]; unfold fullTurn; ring

theorem Mks.later (h : Mks e a m) {b : ℝ} (hab : a ≤ b) : Mks e b m := by
  obtain ⟨S, Z, h1, h2⟩ := h
  obtain ⟨r, rfl⟩ : ∃ r : ℝ≥0, b = a + r := ⟨⟨b - a, sub_nonneg.2 hab⟩, by change b = a + (b - a); ring⟩
  refine ⟨S, fun i t => Z i (r + t), fun i => force_later (h1 i) r, fun t => ?_⟩
  have h3 := h2 (r + t)
  rw [NNReal.coe_add, ← add_assoc] at h3
  exact h3

/-- **The words of the run after its last change.** -/
theorem run_mks (hp : p.sector K) (hu : u.valid) : ∀ᵐ x ∂wpField p.r, let c := run u p (sectorField p x)
    c.stages ≠ [] → ∀ a, (∀ i ∈ c.stages, i.2 ≤ a) → Mks c.e a c.marks := by
  have hF : Choice p fun a h => jointDisk p.q p.b ((p.C,a),h) := choice_jointDisk hp.2.2.1.1
  obtain ⟨κ, hκ, W, hW, hE⟩ := run_ends hp hF hu
  set F : CircleWord → DiskField → Radial := fun a h => jointDisk p.q p.b ((p.C,a),h) with hFd
  have k1 : ∀ᵐ x ∂wpField p.r, ∀ (k : κ),
      (((W k).X x).1, ((rd F ((W k).X x), ((W k).X x).2) : DiskPair)) ∉ eqnZ (W k).S ∧
      (((W k).X x).1, ((rd F ((W k).X x), ((W k).X x).2) : DiskPair)) ∉ colZ (W k).S := by
    refine ae_all_iff.2 fun k => (?_ : ∀ᵐ x ∂wpField p.r, _ ∧ _)
    exact (hW k _ (read_null hF hp (W k).stage (nul_eqn hp (W k).stage))).and
        (hW k _ (read_null hF hp (W k).stage (nul_col hp (W k).stage)))
  filter_upwards [k1, hE, shiftStep K p u hp hu] with x a1 a3 a6
  have hc : run u p (sectorField p x) = turned (lowerWall p x.rep).sequence.groundIndex (run u p x.rep) := a6 _
  rw [hc]
  intro c hne a ha
  refine Mks.turned (e := (run u p x.rep).e) (m := (run u p x.rep).marks) ?_ _
  have hne : (run u p x.rep).stages ≠ [] := hne
  obtain ⟨⟨k, hkE⟩, a3⟩ := a3
  obtain ⟨hI, hL⟩ := a3 k hkE
  obtain ⟨b2, b3⟩ := a1 k
  have hst := (W k).stage
  obtain ⟨i₀, hi₀, hi₀'⟩ := hL (hI.stages ▸ hne)
  have hya : ((W k).X x).1.2.2.1 ≤ a := by rw [← hi₀']; exact ha i₀ (hI.stages ▸ hi₀)
  refine Mks.later ?_ hya
  refine ⟨(W k).S, gpd (W k).S (rd F ((W k).X x)), fun i => N40_3Fin.Inv.force hI hst b2 b3 i, fun t => ?_⟩
  have hmk : (run u p x.rep).marks (((W k).X x).1.2.2.1 + t) = wd (W k).S ((rd F ((W k).X x)).W t) fun i => (rd F ((W k).X x)).V i t := by
    have := hI.marks t
    rw [atCut_eq_wd hI.held.shp] at this
    exact this
  rw [hmk]
  refine ⟨shape_wd _ _, ?_, fun i => gpS_wd _ _ i⟩
  have h2 : (run u p x.rep).e.U (((W k).X x).1.2.2.1 + t) = -(rd F ((W k).X x)).W t := hI.driver t
  show (rd F ((W k).X x)).W t = _
  rw [h2, neg_neg]

theorem turn_tw (c δ : ℝ) (x : CircleWord) : (tw c x).turn δ = tw c (x.turn δ) := by
  unfold tw CircleWord.turn; simp; ring_nf

theorem past_add (e : PlaneRay) (n : ℤ) (t : ℝ) : (e.addIndex n).past t = e.past t := by
  funext r
  show (cis (e.U (min r t) + n * fullTurn), _, _) = (cis (e.U (min r t)), _, _)
  rw [show cis (e.U (min r t) + n * fullTurn) = cis (e.U (min r t)) from ?_]; rfl
  unfold cis fullTurn
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
  push_cast; ring

/-- **At a change the word is turned.** -/
theorem run_trn (hp : p.sector K) {T : PlaneStop} {θ : ℝ} (hu : (snc u T θ).valid) : ∀ᵐ x ∂wpField p.r,
    let c := run u p (sectorField p x)
    c.done = false → ∀ s, T c.stages c.e = some s →
      (run (snc u T θ) p (sectorField p x)).marks s = (c.marks s).turn ((θ - c.angle) * p.σ / lam p.q) := by
  obtain ⟨hv, hT, hθ⟩ := snc_valid.1 hu
  have hF : Choice p fun a h => jointDisk p.q p.b ((p.C,a),h) := choice_jointDisk hp.2.2.1.1
  have hD := stop_data (θ₀ := u.first) (v := u.changes) (T := T) hp hF hv hT (Θ := {θ}) (countable_singleton θ) (singleton_subset_iff.2 hθ)
    (M := fun _ _ _ => ∅) fun S j θ hs => ?_
  · filter_upwards [hD, shiftStep K p u hp hv, shiftStep K p _ hp hu] with x a1 a2 a3
    have e1 : run u p (sectorField p x) = turned (lowerWall p x.rep).sequence.groundIndex (run u p x.rep) := a2 _
    have e2 : run (snc u T θ) p (sectorField p x) = turned (lowerWall p x.rep).sequence.groundIndex (run (snc u T θ) p x.rep) := a3 _
    intro c hd s hs
    have hd' : (run u p x.rep).done = false := by have h : (run u p (sectorField p x)).done = false := hd; rw [e1] at h; exact h
    have hs' : T (run u p x.rep).stages (run u p x.rep).e = some s := by
      have h1 : T (run u p (sectorField p x)).stages (run u p (sectorField p x)).e = some s := hs
      rw [e1] at h1
      obtain ⟨s', h2, h3⟩ := stop_det (e' := (run u p x.rep).e) hT h1 (past_add _ _ _)
      rw [stop_same hT h1 h3 (past_add _ _ _)]; exact h3
    obtain ⟨S, j, θ₀, X, v', b1, b2, b3, -, b4⟩ := a1 hd' s hs'
    obtain ⟨X', c1, -, c3⟩ := b4 θ rfl
    rcases snc_cases (p := p) (h := x.rep) (u := u) (θ := θ) hT with ⟨-, -, -, -, h1⟩ | ⟨t, h1, h2, h3, -⟩
    · rw [h1 hd'] at hs'; exact absurd hs' (by simp)
    obtain rfl : t = s := Option.some.inj (h2.symm.trans hs')
    have k1 := c3.marks 0
    rw [c3.ok.frm.cut, c1, NNReal.coe_zero, add_zero] at k1
    have k2 : (nxt S j (dlt p θ₀ θ) θ₀ X.1 (rd (fun a h => jointDisk p.q p.b ((p.C,a),h)) X) v').2.2.1 = t := b3
    have k3 := b2.marks v'
    rw [b3, atCut_eq_wd b2.held.shp] at k3
    have key : (run (snc u T θ) p x.rep).marks t = ((run u p x.rep).marks t).turn ((θ - (run u p x.rep).angle) * p.σ / lam p.q) := by
      have ha : (run u p x.rep).angle = θ₀ := b2.angle
      rw [h3, ha]
      show (changeF (fun a h => jointDisk p.q p.b ((p.C,a),h)) (run u p x.rep) p x.rep t θ).marks t = _
      rw [k2] at k1
      exact k1.trans (congrArg (fun z => CircleWord.turn z _) k3).symm
    show (run (snc u T θ) p (sectorField p x)).marks t = ((run u p (sectorField p x)).marks t).turn ((θ - (run u p (sectorField p x)).angle) * p.σ / lam p.q)
    rw [e1, e2]
    show tw _ ((run (snc u T θ) p x.rep).marks t) = (tw _ ((run u p x.rep).marks t)).turn _
    rw [key, turn_tw]; rfl
  · exact ⟨MeasurableSet.empty, fun _ _ => ae_of_all _ fun _ h => h⟩

end IGBlueprint.Lib.N40_4Fin
