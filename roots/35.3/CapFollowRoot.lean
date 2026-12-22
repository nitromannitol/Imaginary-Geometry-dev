/-
Root file of a node that is not finished; not part of the library. It derives its last theorem from the
pieces stated here; the pieces carry `sorry`. HANDOVER-35.3-42.2.md says which of them are proved, and in
which module.
-/
import Lean
import IGBlueprint.Targets
import IGBlueprint.S21Radial
import IGBlueprint.S24Window
import IGBlueprint.Lib.RadialFlow
import IGBlueprint.Lib.N20_2ColD

/-! Node 35.3, `capFollow35` of `AdvanceRoot.lean`. Pieces are stated; `capFollow35` is
derived from `driver35`, `hullSmall35` (both proved in the library), `cutOrder35` and `step35`.
`zero35`, `stop35`, `rebase35` are the suppliers of `step35`; that derivation is not yet written.

Chaining: it is enough to follow for a very short time from a rational radial time at which the other
branch has passed. Compactness of the time interval then walks from `τ` to `q'`.

`step35`: domain Markov (`DiskKernels`, node 21.1) for the branch to `v` at the time `p` and for the
branch to `u` at the record stop where it has covered the same cut (`stop35`). The two new charts
differ by an automorphism of the disk (`rebase35`). Then the two branches of one field near the start
agree (`zero35`, node 24.1 in one common half-plane window). `disk_turn35` is not used. -/

set_option autoImplicit false

open Lean Elab Command in
/-- `#leftovers T`: every declaration under `T` that contains `sorry` itself, and every non-standard axiom. -/
elab "#leftovers " n:ident : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let mut seen : NameSet := ({} : NameSet).insert c
  let mut st : Array Name := #[c]
  let mut out : Array Name := #[]
  let mut blind : Array Name := #[]
  while !st.isEmpty do
    let m := st.back!
    st := st.pop
    let some ci := env.find? m | continue
    if let .axiomInfo _ := ci then
      unless [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx].contains m do out := out.push m
    if let .thmInfo t := ci then
      if t.value.hasSyntheticSorry then blind := blind.push m
    let used := ci.getUsedConstantsAsSet
    if used.contains ``sorryAx then out := out.push m
    for u in used do
      unless seen.contains u do
        seen := seen.insert u
        st := st.push u
  logInfo m!"LEFTOVERS {c}: {out.size} open, {seen.size} constants seen\n{"\n".intercalate (out.toList.map toString)}\nERRORS {blind.toList}"

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint.Lib IGBlueprint.Lib.N20_2

/-- The branch of a radial path towards `v`, cut at radial time `τ`. -/
noncomputable def radialCut35 (r : Radial) (v : ℂ) (τ : ℝ≥0) : Curve :=
  (Curve.ofFun fun s => pt (r.tip ((τ:ℝ)*s).toNNReal)).map (diskToHalf v)

/-! ### Pieces of the other root (c6) -/

theorem driver35 (K : ℝ) (w : Word) (hK : 4 < K) (v : ℂ) (hv : v ∈ H)
    (hiv : interiorGraph K w v) :
    ∀ᵐ h ∂w.field K, Continuous (radialTarget K w v h).W ∧
      (radialTarget K w v h).W 0 = (w.circular K v).w := by
  sorry

theorem hullSmall35 (W : Angle) (hW : Continuous W) (τ : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ q q' : ℝ≥0, q ≤ q' → (τ:ℝ)-δ ≤ q → (q':ℝ) ≤ τ+δ →
      ∀ z ∈ radialDomain W q, z ∉ radialDomain W q' →
        ‖radialMap W q z - cis (W q)‖ < ε := by
  sorry

/-! ### Pieces of this root -/

/-- OPEN, deterministic, about curves. Cuts of one radial branch which lie on a curve `c` lie on it in
the order of their times.
The same for every `K`: the trace grows strictly with the radial time, and the constant-clock
representative of a curve has no pauses, so a prefix which is not constant fixes its parameter. -/
theorem cutOrder35 (r : Radial) (hr : r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0))
    (v : ℂ) (hv : v ∈ H) (c : Curve) (τ : ℝ≥0) (s : ℝ) (hs : s ∈ unitInterval)
    (he : c.part 0 s = radialCut35 r v τ) :
    (∀ p ≤ τ, ∃ s0 ∈ Icc 0 s, c.part 0 s0 = radialCut35 r v p) ∧
    (∀ (τ' : ℝ≥0) (s1 : ℝ), τ ≤ τ' → s1 ∈ unitInterval → c.part 0 s1 = radialCut35 r v τ' →
      ∃ s' ∈ Icc s 1, c.part 0 s' = radialCut35 r v τ') := by
  sorry

/-- OPEN, the probability. `capFollow35` from a fixed time `p` at which the branch to `u` has passed,
and only as long as the branch to `v` stays in a cap whose radius is small against the distance of the
other target from the circle.

Test. 4<K<6, 6≤K<8, K≥8: the other target is not separated while the removed set is in the cap, and the
branches agree until separation (IG.tex, prop:finiteinterior); merged partial sums stay above -2, so a
mark at the tip or in the cap gives no threshold. `p = 0`: this is the launch. A pocket which closes
inside the cap contains neither target. -/
theorem step35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (v u : ℂ) (hv : v ∈ H) (hu : u ∈ H) (hne : u ≠ v)
    (hiv : interiorGraph K w v) (hiu : interiorGraph K w u) (p : ℝ≥0) :
    ∀ᵐ h ∂w.field K, let r := radialTarget K w v h
      (u-v)/(u-star v) ∈ r.dom p →
      ∀ s ∈ unitInterval, (interiorTarget K w u h).part 0 s = radialCut35 r v p →
      ∀ q' : ℝ≥0, p ≤ q' →
        (∀ y ∈ r.dom p, y ∉ r.dom q' →
          ‖r.g p y - cis (r.W p)‖ < (1 - ‖r.g p ((u-v)/(u-star v))‖)/100) →
        ∃ s' ∈ unitInterval, s ≤ s' ∧
          (interiorTarget K w u h).part 0 s' = radialCut35 r v q' := by
  sorry

/-! ### Suppliers of `step35` -/

/-- An automorphism of the disk. -/
def DiskAut35 (T : ℂ → ℂ) :=
  ∃ θ : ℝ, ∃ c ∈ D, T = fun d => cis θ * ((d + c)/(1 + star c * d))

/-- `a'`, `C'` are the boundary data of `a`, `C` seen through the automorphism `T`, with `L` the branch
of `arg T'`. The harmonic identity fixes the marks, their lifts and the constant. -/
def Partner35 (K : ℝ) (a : CircleWord) (C : ℝ) (a' : CircleWord) (C' : ℝ) (T : ℂ → ℂ) (L : ℂ → ℝ) :=
  DiskAut35 T ∧ a'.legal ∧ a'.total = K-6 ∧ a'.strength K = 0 ∧ cis a.w = T (cis a'.w) ∧
  ContinuousOn L D ∧ (∀ d ∈ D, cis (L d) * (‖deriv T d‖ : ℂ) = deriv T d) ∧
  ∀ d ∈ D, a'.harmonic K C' d = a.harmonic K C (T d) - chi K * L d

/-- A map of the disk on the sphere. -/
def sphT35 (T : ℂ → ℂ) (x : Sph) : Sph := x.elim x (fun d => pt (T d))

/-- OPEN. Two radial branches of one field agree near the start. `a` is seen from the target `0`, `a'`
from the target `T 0`.

Test. 4<K<6, 6≤K<8, K≥8: the other target `T 0` is outside the cap, so not separated; target invariance.
Proof: `n24_1` for the openings `⟨a, i, R, x⟩` and `⟨a', z, R, x⟩`, `z` the image of `T 0` in the chart
of the first, `R` small against `1 - ‖T 0‖`: the two words and the two local fields are equal. A mark at
the antipode of the tip is avoided by moving `i`. -/
theorem zero35 (K : ℝ) (hK : 4 < K) (a : CircleWord) (C : ℝ) (a' : CircleWord) (C' : ℝ)
    (T : ℂ → ℂ) (L : ℂ → ℝ) (ha : a.legal) (hat : a.total = K-6) (has : a.strength K = 0)
    (hp : Partner35 K a C a' C' T L) (F : DiskField → Radial) (hF : DiskVersion K 0 C' a' F) :
    ∀ᵐ x ∂diskK K 0 C a, let r' := F (coordField dWin T L (chi K) x.2)
      ∀ q' : ℝ≥0, (∀ y ∈ D, y ∉ x.1.dom q' → ‖y - cis a.w‖ < (1 - ‖T 0‖)/100) →
        ∃ s' ∈ unitInterval, (r'.path.map (sphT35 T)).part 0 s' =
          Curve.ofFun fun s => pt (x.1.tip ((q':ℝ)*s).toNNReal) := by
  sorry

/-- OPEN. The radial time at which the branch to `u` has covered the cut `p` of the branch to `v` is a
record stop of its own law (one of countably many bounded ones).
The same for every `K`: the conformal radius at `v` of the complement of the curve so far is read from
the record of the branch to `u`. -/
theorem stop35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (v u : ℂ) (hv : v ∈ H) (hu : u ∈ H) (hne : u ≠ v)
    (hiv : interiorGraph K w v) (hiu : interiorGraph K w u) (p : ℝ≥0) :
    ∃ σ : ℕ → Radial → ℝ≥0,
      (∀ n, RecordStop (radial K (0/Real.sqrt K) (w.circular K u)) Radial.past (σ n)) ∧
      ∀ᵐ h ∂w.field K, let r := radialTarget K w v h
        let r2 := radialTarget K w u h
        (u-v)/(u-star v) ∈ r.dom p →
        (∃ s ∈ unitInterval, (interiorTarget K w u h).part 0 s = radialCut35 r v p) →
        ∃ n, radialCut35 r2 u (σ n r2) = radialCut35 r v p := by
  sorry

/-- OPEN, the change of target at a common cut. The two new charts differ by an automorphism of the disk
which carries boundary data, field and inverse maps.
The same for every `K`: a force point is the image of a point of the boundary of the cut domain, and both
charts see the same domain. -/
theorem rebase35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (v u : ℂ) (hv : v ∈ H) (hu : u ∈ H) (hne : u ≠ v)
    (hiv : interiorGraph K w v) (hiu : interiorGraph K w u) :
    ∀ᵐ h ∂w.field K, let r := radialTarget K w v h
      let r2 := radialTarget K w u h
      ∀ p σ : ℝ≥0, (u-v)/(u-star v) ∈ r.dom p → radialCut35 r2 u σ = radialCut35 r v p →
      ∃ (T : ℂ → ℂ) (L : ℂ → ℝ),
        Partner35 K (r.atCut (w.circular K v) p) (w.diskConstant K v)
          (r2.atCut (w.circular K u) σ) (w.diskConstant K u) T L ∧
        T 0 = r.g p ((u-v)/(u-star v)) ∧
        r2.rechart ((w.circular K u).strength K) (chi K) 0 σ (diskTargetField K u h) =
          coordField dWin T L (chi K)
            (r.rechart ((w.circular K v).strength K) (chi K) 0 p (diskTargetField K v h)) ∧
        ∀ d ∈ closure D, diskToHalf u (pt (r2.inv σ d)) = diskToHalf v (pt (r.inv p (T d))) := by
  sorry

/-! ### The derivation -/

theorem ratTime35 (τ : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : ℚ≥0, (q:ℝ≥0) ≤ τ ∧ (τ:ℝ)-δ ≤ ((q:ℝ≥0):ℝ) := by
  by_cases h : (τ:ℝ) ≤ δ
  · exact ⟨0, by simp, by simp [h]⟩
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (τ:ℝ)-δ < τ by linarith)
  have hq : 0 ≤ q := by
    have : (0:ℝ) ≤ (q:ℝ) := by linarith
    exact_mod_cast this
  have e : (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = (q:ℝ) := by
    have : ((q.toNNRat : ℚ≥0) : ℚ) = q := Rat.coe_toNNRat q hq
    change ((q.toNNRat : ℚ≥0) : ℝ) = (q:ℝ)
    rw [← Rat.cast_nnratCast, this]
  refine ⟨q.toNNRat, ?_, by rw [e]; exact h1.le⟩
  rw [← NNReal.coe_le_coe, e]
  exact h2.le

/-- `hullSmall35`, uniformly up to a time. -/
theorem hullUnif35 (W : Angle) (hW : Continuous W) (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ d > (0:ℝ), ∀ q1 q2 : ℝ≥0, q1 ≤ q2 → q2 ≤ T → (q2:ℝ) - q1 ≤ d →
      ∀ y ∈ radialDomain W q1, y ∉ radialDomain W q2 → ‖radialMap W q1 y - cis (W q1)‖ < ε := by
  choose δ hδ H using fun t : ℝ≥0 => hullSmall35 W hW t ε hε
  obtain ⟨e, he, hb⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc (a := (0:ℝ≥0)) (b := T)) (c := fun t : ℝ≥0 => Metric.ball t (δ t))
    (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (hδ x)⟩)
  refine ⟨e/2, half_pos he, fun q1 q2 h12 h2T hd => ?_⟩
  obtain ⟨t, ht⟩ := hb q1 ⟨bot_le, h12.trans h2T⟩
  have h12r : (q1:ℝ) ≤ q2 := NNReal.coe_le_coe.2 h12
  have m1 := ht (Metric.mem_ball_self he)
  have m2 : q2 ∈ Metric.ball q1 e := by
    rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  have m2' := ht m2
  rw [Metric.mem_ball, NNReal.dist_eq, abs_lt] at m1 m2'
  exact H t q1 q2 h12 (by linarith [m1.1]) (by linarith [m2'.2])

/-- The words of `roots/35.3/AdvanceRoot.lean`. -/
theorem capFollow35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (v u : ℂ) (hv : v ∈ H) (hu : u ∈ H) (hne : u ≠ v)
    (hiv : interiorGraph K w v) (hiu : interiorGraph K w u)
    (q : ℝ≥0) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ᵐ h ∂w.field K, let r := radialTarget K w v h
      (u-v)/(u-star v) ∈ r.dom q → ρ < ‖r.g q ((u-v)/(u-star v)) - cis (r.W q)‖ →
      ∀ τ q' : ℝ≥0, q ≤ τ → τ ≤ q' →
        (∀ z ∈ r.dom q, z ∉ r.dom q' → ‖r.g q z - cis (r.W q)‖ < ρ) →
        ∀ s ∈ unitInterval, (interiorTarget K w u h).part 0 s = radialCut35 r v τ →
          ∃ s' ∈ unitInterval, s ≤ s' ∧
            (interiorTarget K w u h).part 0 s' = radialCut35 r v q' := by
  have hstep := ae_all_iff.2 fun p : ℚ≥0 => step35 K w hK hw v u hv hu hne hiv hiu p
  filter_upwards [hstep, driver35 K w hK v hv hiv, hiv.2.2.2.2.2] with h hs hd hr
  intro r hzq hfar τ q' hqτ hτq' hsmall s hsI he
  have hz' : (u-v)/(u-star v) ∈ radialDomain r.W q' := by
    by_contra hn
    exact lt_asymm hfar (hsmall _ hzq hn)
  obtain ⟨Y, hY⟩ := hz'
  have hg : ∀ t ≤ q', r.g t ((u-v)/(u-star v)) = Y t := fun t ht =>
    radialMap_eq (diskSol_restrict ht hY)
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 q'.coe_nonneg⟩
    (continuousOn_const.sub (diskSol_continuousOn hY).norm :
      ContinuousOn (fun t => 1 - ‖Y t‖) (Icc 0 (q':ℝ)))
  obtain ⟨m, hme⟩ : ∃ m : ℝ, m = 1 - ‖Y x‖ := ⟨_, rfl⟩
  have hm : 0 < m := by
    have : ‖Y x‖ < 1 := mem_ball_zero_iff.1 (show Y x ∈ Metric.ball (0:ℂ) 1 from hY.2.1 hx)
    linarith
  obtain ⟨d, hd0, hunif⟩ := hullUnif35 r.W hd.1 q' (m/100) (by linarith)
  obtain ⟨e, hee⟩ : ∃ e : ℝ≥0, e = (d/2).toNNReal := ⟨_, rfl⟩
  have her : (e:ℝ) = d/2 := by rw [hee, Real.coe_toNNReal _ (half_pos hd0).le]
  have walk : ∀ n : ℕ, ∃ sn ∈ unitInterval, s ≤ sn ∧
      (interiorTarget K w u h).part 0 sn = radialCut35 r v (min q' (τ + n * e)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨s, hsI, le_rfl, ?_⟩
      rw [Nat.cast_zero, zero_mul, add_zero, min_eq_right hτq']
      exact he
    | succ n ih =>
      obtain ⟨sn, hsn, hssn, hpart⟩ := ih
      obtain ⟨t, hte⟩ : ∃ t : ℝ≥0, t = min q' (τ + n * e) := ⟨_, rfl⟩
      obtain ⟨t', ht'e⟩ : ∃ t' : ℝ≥0, t' = min q' (τ + (n+1 : ℕ) * e) := ⟨_, rfl⟩
      rw [← hte] at hpart
      rw [← ht'e]
      have hn1 : τ + ((n+1 : ℕ) : ℝ≥0) * e = (τ + n * e) + e := by
        push_cast; ring
      have htt' : t ≤ t' := by
        rw [hte, ht'e, hn1]; exact min_le_min le_rfl le_self_add
      have ht'q : t' ≤ q' := ht'e ▸ min_le_left _ _
      have ht'e2 : t' ≤ t + e := by
        rw [hte, ht'e, hn1, ← min_add_add_right]
        exact min_le_min le_self_add le_rfl
      obtain ⟨p, hpt, hpd⟩ := ratTime35 t (d/4) (by linarith)
      have hpq : (p:ℝ≥0) ≤ q' := hpt.trans (htt'.trans ht'q)
      have ord := cutOrder35 r hr v hv _ t sn hsn hpart
      obtain ⟨s0, hs0, hp0⟩ := ord.1 p hpt
      have hs0I : s0 ∈ unitInterval := ⟨hs0.1, hs0.2.trans hsn.2⟩
      have hzp : (u-v)/(u-star v) ∈ r.dom p :=
        radialDomain_anti hpq (show (u-v)/(u-star v) ∈ radialDomain r.W q' from ⟨Y, hY⟩)
      have hcap : ∀ y ∈ r.dom p, y ∉ r.dom t' →
          ‖r.g p y - cis (r.W p)‖ < (1 - ‖r.g p ((u-v)/(u-star v))‖)/100 := by
        intro y hy hy'
        have h1 : ((t':ℝ≥0):ℝ) - ((p:ℝ≥0):ℝ) ≤ d := by
          have := NNReal.coe_le_coe.2 ht'e2
          rw [NNReal.coe_add, her] at this
          linarith
        have h2 := hunif p t' (hpt.trans htt') ht'q h1 y hy hy'
        have h3 : m ≤ 1 - ‖Y ((p:ℝ≥0):ℝ)‖ :=
          hme ▸ hmin ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 hpq⟩
        rw [hg p hpq]
        exact h2.trans_le (by linarith)
      obtain ⟨s1, hs1, _, hp1⟩ := hs p hzp s0 hs0I hp0 t' (hpt.trans htt') hcap
      obtain ⟨s2, hs2, hp2⟩ := ord.2 t' s1 htt' hs1 hp1
      exact ⟨s2, ⟨hsn.1.trans hs2.1, hs2.2⟩, hssn.trans hs2.1, hp2⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (((q':ℝ) - τ) / (d/2))
  obtain ⟨sn, hsn, hssn, hpart⟩ := walk n
  have hfin : min q' (τ + n * e) = q' := by
    apply min_eq_left
    rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, her]
    rw [div_le_iff₀ (half_pos hd0)] at hn
    linarith
  rw [hfin] at hpart
  exact ⟨sn, hsn, hssn, hpart⟩

end IGBlueprint.Lib.N35_3

#leftovers IGBlueprint.Lib.N35_3.capFollow35
