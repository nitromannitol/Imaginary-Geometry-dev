import IGBlueprint.Lib.N35_1Read
import IGBlueprint.Lib.P6bMerge

/-!
Which of two escaping labels is visited first is read from their lines (`OrderStmt`).

The windows at a label are the parts of the domain that the inversion sends into one window of the
inverted domain. A line stopped on them is one function of the field, both on the whole plane and on
the inverted domain. On the plane, two lines that stay in a closed part fix the two rays up to a
turn, hence the port of the two, hence which seed the ray of the inversion meets first. One window of
the inverted domain carries this to the growth. This is the argument of `N35_1Read` for the round
exterior.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.P6b
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 N25_2 N27_5 LQGMetric InteractingSLE.GFF
open IGBlueprint.Lib.N35_1
open private measurable_meets from IGBlueprint.Lib.N35_1Merge
open private conn_punct inv_facts isClosed_sent from IGBlueprint.Lib.P6bMerge

/-! ### Curves that stay in a set -/

/-- All points of all the curves lie in `K`. -/
private def Stays (B : ℕ → Curve) (K : Set ℂ) : Prop := ∀ k, ∀ u ∈ (B k).finiteTrace, u ∈ K

private theorem measurableSet_stays {K : Set ℂ} (hK : IsClosed K) :
    MeasurableSet {B : ℕ → Curve | Stays B K} := by
  have h : Measurable fun B : ℕ → Curve => ∀ k, ¬∃ u ∈ (B k).finiteTrace, u ∈ Kᶜ :=
    Measurable.forall fun k =>
      Measurable.not (measurable_meets (measurable_pi_apply k) hK.isOpen_compl)
  have e : {B : ℕ → Curve | Stays B K}
      = {B | ∀ k, ¬∃ u ∈ (B k).finiteTrace, u ∈ Kᶜ} := by
    ext B
    simp only [Stays, mem_ofPred_eq, mem_compl_iff, not_exists, not_and, not_not]
  rw [e]
  exact measurableSet_setOfPred.2 h

private theorem map_dil_one (c : Curve) : c.map (dilation (1:ℝ)⁻¹) = c := by
  have h : (dilation (1:ℝ)⁻¹ : Sph → Sph) = id := by
    funext q
    induction q using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change pt ((((1:ℝ)⁻¹ : ℝ) : ℂ) * z) = pt z
      rw [inv_one, Complex.ofReal_one, one_mul]
  rw [h]
  exact N61_1.map_id_curve c

private theorem shrink_one (V : Window) : shrink 1 V = V := by
  refine TopologicalSpace.Opens.ext ?_
  change points (shrink 1 V) = points V
  rw [points_shrink]
  simp only [Complex.ofReal_one, one_mul, ofPred_mem_eq]

/-- A plane line whose stops on the windows of `D` stay in a closed part of `D` is exhausted by
these stops. -/
private theorem stays_exhaust {e : PlaneRay} (hg : e.generated) {D : Window} {V : ℕ → Window}
    (hV : Exhausts D V) {K : Set ℂ} (hK : IsClosed K) (hKD : K ⊆ points D) (h0K : (0:ℂ) ∈ K)
    (htr : ∀ k, ∀ u ∈ (e.exitPath (V k)).finiteTrace, u ∈ K) :
    ∀ t, ∃ k, t ≤ e.exitTime (V k) := by
  have hcont : Continuous e.η := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h := (hg (t+1)).2.2.1
    exact h.continuousAt (Iic_mem_nhds (by linarith))
  have h0 : Tendsto e.η atBot (𝓝 0) := (hg 0).1
  have hmono : Monotone fun k => points (V k) :=
    monotone_nat_of_le_succ fun k => subset_closure.trans (hV.1 k).2.2
  have hexit : ∀ k, ∃ t, e.η t ∉ points (V k) := fun k =>
    generated_has_exit hg (hV.1 k).1.1 ((hV.1 k).1.2.2.1.isBounded.subset subset_closure)
  refine (stays_of_traces hcont h0 D.isOpen hK hKD h0K V hmono hV.2 (hV.1 0).1.1 hexit
    fun k t ht => htr k (e.η t) ?_).2
  change e.η t ∈ (e.prefixTo (e.exitTime (V k))).finiteTrace
  rw [finiteTrace_prefix hcont h0]
  exact Or.inr ⟨t, ht, rfl⟩

/-! ### The growth -/

/-- The order of the two points on a stopped growth ray is the order of the two labels. -/
private theorem first_of_bef {U : Window} {a : ℂ} {w : ℕ → ℂ} {X : Ray}
    (hmono : ∀ n k, n ≤ k → Ray.endTime (Dt U a) X n ≤ Ray.endTime (Dt U a) X k)
    (hat : ∀ n s, s ≤ Ray.endTime (Dt U a) X n → Ray.atPoint (Dt U a) 0 X s = (X n).η s)
    (hreg : ∀ M, Continuous (X M).η ∧ Tendsto (X M).η atBot (𝓝 0) ∧
      (∀ t, (X M).η t = (X M).η (min (Ray.endTime (Dt U a) X M) t)))
    {i j : ℕ} (hp : push a (w i) ≠ 0) (hq : push a (w j) ≠ 0)
    {φ : Prop} (hvis : (∃ t, At U a w X i t) ∨ ∃ t, At U a w X j t)
    (h1 : φ → ∀ M1 : ℕ, ∃ M, M1 ≤ M ∧ (((∃ s, (X M).η s = push a (w i)) ∨
        ∃ s, (X M).η s = push a (w j)) → Bef (X M).η (push a (w i)) (push a (w j))))
    (h2 : ∀ M1 : ℕ, (∀ M, M1 ≤ M → ((∃ s, (X M).η s = push a (w i)) ∨
        ∃ s, (X M).η s = push a (w j)) ∧ Bef (X M).η (push a (w i)) (push a (w j))) → φ) :
    φ ↔ First U a w X i j := by
  have hlate : ∀ (l : ℕ) (t : ℝ), At U a w X l t → ∀ M0' : ℕ, ∃ M1, M0' ≤ M1 ∧
      ∀ M, M1 ≤ M → t ≤ Ray.endTime (Dt U a) X M ∧ (X M).η t = push a (w l) := by
    intro l t ht M0'
    obtain ⟨⟨m1, hm1⟩, hpt⟩ := ht
    refine ⟨max M0' m1, le_max_left _ _, fun M hM => ?_⟩
    have htM : t ≤ Ray.endTime (Dt U a) X M :=
      hm1.trans (hmono _ _ ((le_max_right _ _).trans hM))
    exact ⟨htM, by rw [← hat M t htM]; exact hpt⟩
  have hv : ∃ M1 : ℕ, ∀ M, M1 ≤ M → (∃ s, (X M).η s = push a (w i)) ∨
      ∃ s, (X M).η s = push a (w j) := by
    rcases hvis with ⟨t, ht⟩ | ⟨t, ht⟩
    · obtain ⟨M1, -, h⟩ := hlate i t ht 0
      exact ⟨M1, fun M hM => Or.inl ⟨t, (h M hM).2⟩⟩
    · obtain ⟨M1, -, h⟩ := hlate j t ht 0
      exact ⟨M1, fun M hM => Or.inr ⟨t, (h M hM).2⟩⟩
  obtain ⟨M1, hM1⟩ := hv
  constructor
  · intro h
    obtain ⟨M, hM, hbM⟩ := h1 h M1
    have hb := hbM (hM1 M hM)
    obtain ⟨s, hsi, hno⟩ := (bef_iff (hreg M).1 (hreg M).2.1 hp hq).1 hb
    set s' := min (Ray.endTime (Dt U a) X M) s with hs'
    have hs'M : s' ≤ Ray.endTime (Dt U a) X M := min_le_left _ _
    refine ⟨s', ⟨⟨M, hs'M⟩, ?_⟩, fun t ht hAt => ?_⟩
    · rw [hat M s' hs'M, hs', ← (hreg M).2.2]
      exact hsi
    · have htM : t ≤ Ray.endTime (Dt U a) X M := ht.trans hs'M
      refine hno t (ht.trans (min_le_right _ _)) ?_
      rw [← hat M t htM]
      exact hAt.2
  · rintro ⟨s, hsi, hno⟩
    obtain ⟨M2, -, h⟩ := hlate i s hsi 0
    refine h2 M2 fun M hM => ⟨Or.inl ⟨s, (h M hM).2⟩,
      (bef_iff (hreg M).1 (hreg M).2.1 hp hq).2 ⟨s, (h M hM).2, fun t ht htq => ?_⟩⟩
    have htM : t ≤ Ray.endTime (Dt U a) X M := ht.trans (h M hM).1
    exact hno t ht ⟨⟨M, htM⟩, by rw [hat M t htM]; exact htq⟩

/-! ### The statement -/

/-- **Which of two escaping labels is visited first is read from their lines.** -/
theorem orderStmt (h1 : DomainStmt) (h2 : GrowthStmt) : OrderStmt := by
  intro Ω _ U a m θ P z w A B d
  obtain ⟨hop, hprop, -⟩ := h1 U a m d.dom
  obtain ⟨hex, hgrowlaw, hrays⟩ := h2 U a m d.dom
  have hDt : points (Dt U a) = dt U a := hop.interior_eq
  let E : ℕ → Window := exhauster (Dt U a)
  have hEd : E = exhauster (Dt U a) := rfl
  have hEE : ∀ n, closure (points (E n)) ⊆ points (E (n+1)) := fun n => (hex.1 n).2.2
  have hEc : ∀ n, IsCompact (closure (points (E n))) := fun n => (hex.1 n).1.2.2.1
  have hEdt : ∀ n, closure (points (E n)) ⊆ dt U a := fun n => hDt ▸ (hex.1 n).1.2.2.2
  have hEm : Monotone fun n => points (E n) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (hEE n)
  -- the labels
  have hsame := d.l.1.2.2.2
  have htop : U ≠ ⊤ := d.l.1.1.2.1
  have hwU : ∀ l, w l ∈ points U := fun l => (hsame.2.2.2.2 l).1
  let zz : ℕ → ℂ := fun l => w l - a
  have hzz : zz = fun l => w l - a := rfl
  have hzz0 : ∀ l, (zz l)⁻¹ ≠ 0 := fun l =>
    inv_ne_zero (sub_ne_zero.2 fun h => d.dom.centre (h ▸ hwU l))
  have hzzne : ∀ l, w l ≠ a := fun l h => d.dom.centre (h ▸ hwU l)
  have hzzinj : Function.Injective zz := fun i j h => d.distinct (sub_left_injective h)
  have hn0 : ∀ l, ∃ n, (zz l)⁻¹ ∈ points (E n) := by
    intro l
    have h : (zz l)⁻¹ ∈ dt U a := by
      refine Or.inr ?_
      have e : back a (zz l)⁻¹ = w l := by
        simp only [back, hzz, inv_inv]
        ring
      rw [e]
      exact hwU l
    rw [← hDt, ← hex.2, mem_iUnion] at h
    exact h
  choose n0 hn0 using hn0
  -- the windows at the labels
  let Uw : ℕ → Window := fun l => around U (w l)
  have hUd : Uw = fun l => around U (w l) := rfl
  have hptU : ∀ l u, u ∈ points (Uw l) ↔ u + w l ∈ points U := by
    intro l u
    have h : points (win {u | u + w l ∈ points U}) = {u | u + w l ∈ points U} :=
      (U.isOpen.preimage (continuous_id.add continuous_const)).interior_eq
    simp only [hUd, around]
    rw [ite_eq_right htop, h, mem_ofPred_eq]
  let s2 := Seed.flow 2 0 0
  have hs2 : s2 = Seed.flow 2 0 0 := rfl
  let mm : ℕ → ℂ → ℝ := fun l u => m (u + w l) + θ * s2.σ
  have hmm : mm = fun l u => m (u + w l) + θ * s2.σ := rfl
  have hpd : ∀ l, properData (Uw l) (mm l) := fun l => (extra_law A.sample d.l.1 l).1
  have hexU : ∀ l, Exhausts (Uw l) (exhauster (Uw l)) := fun l =>
    exhausts_of (hpd l).2.1 (hpd l).2.2.1
  let Ds : ℕ → ℕ → Set ℂ := fun l n =>
    {u | u + w l ≠ a ∧ (u + w l - a)⁻¹ ∈ points (E (n + n0 l + 1))}
  have hDs : Ds = fun l n =>
    {u | u + w l ≠ a ∧ (u + w l - a)⁻¹ ∈ points (E (n + n0 l + 1))} := rfl
  have hDso : ∀ l n, IsOpen (Ds l n) := by
    intro l n
    have h : ContinuousOn (fun u : ℂ => (u + w l - a)⁻¹) {u | u + w l ≠ a} :=
      ((continuous_id.add continuous_const).sub continuous_const).continuousOn.inv₀
        fun u hu => sub_ne_zero.2 hu
    exact h.isOpen_inter_preimage
      (isOpen_ne_fun (continuous_id.add continuous_const) continuous_const)
      (E (n + n0 l + 1)).isOpen
  let D : ℕ → ℕ → Window := fun l n => win (Ds l n)
  have hDd : D = fun l n => win (Ds l n) := rfl
  have hptD : ∀ l n, points (D l n) = Ds l n := fun l n => (hDso l n).interior_eq
  let Kl : ℕ → ℕ → Set ℂ := fun l n =>
    {u | u + w l ∈ {v : ℂ | v ≠ a ∧ (v - a)⁻¹ ∈ closure (points (E (n + n0 l)))}}
  have hKl : Kl = fun l n =>
    {u | u + w l ∈ {v : ℂ | v ≠ a ∧ (v - a)⁻¹ ∈ closure (points (E (n + n0 l)))}} := rfl
  have hKlc : ∀ l n, IsClosed (Kl l n) := fun l n =>
    (isClosed_sent (hEc _)).preimage (continuous_id.add continuous_const)
  have hKD : ∀ l n, Kl l n ⊆ points (D l n) := fun l n u hu => by
    rw [hptD]
    exact ⟨hu.1, hEE _ hu.2⟩
  have hzE : ∀ l n, (zz l)⁻¹ ∈ points (E (n + n0 l)) := fun l n =>
    hEm (Nat.le_add_left _ _) (hn0 l)
  have h0K : ∀ l n, (0:ℂ) ∈ Kl l n := fun l n => by
    change 0 + w l ≠ a ∧ (0 + w l - a)⁻¹ ∈ closure (points (E (n + n0 l)))
    rw [zero_add]
    exact ⟨hzzne l, subset_closure (hzE l n)⟩
  have h0D : ∀ l n, (0:ℂ) ∈ points (D l n) := fun l n => hKD l n (h0K l n)
  have hDc : ∀ l n, IsConnected (points (D l n)) := by
    intro l n
    let N := n + n0 l + 1
    have hN : N = n + n0 l + 1 := rfl
    have e : points (D l n) = (fun y : ℂ => a + y⁻¹ - w l) '' (points (E N) \ {0}) := by
      rw [hptD]
      ext u
      constructor
      · rintro ⟨hu, hm⟩
        refine ⟨(u + w l - a)⁻¹, ⟨hm, inv_ne_zero (sub_ne_zero.2 hu)⟩, ?_⟩
        change a + ((u + w l - a)⁻¹)⁻¹ - w l = u
        rw [inv_inv]
        ring
      · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
        have e1 : a + y⁻¹ - w l + w l - a = y⁻¹ := by ring
        refine ⟨fun h => ?_, ?_⟩
        · rw [h, sub_self] at e1
          exact inv_ne_zero hy0 e1.symm
        · rw [e1, inv_inv]
          exact hy
    rw [e]
    refine (conn_punct (E N).isOpen (hex.1 N).1.2.1 (hex.1 N).1.1).image _ ?_
    refine (continuousOn_const.add (continuousOn_id.inv₀ fun y hy => ?_)).sub continuousOn_const
    exact hy.2
  have hDU : ∀ l n, points (D l n) ⊆ points (Uw l) := by
    intro l n u hu
    rw [hptD] at hu
    rw [hptU]
    have h := hEdt _ (subset_closure hu.2)
    have h' := h.resolve_left (inv_ne_zero (sub_ne_zero.2 hu.1))
    unfold back at h'
    rwa [inv_inv, show a + (u + w l - a) = u + w l by ring] at h'
  let V : ℕ → ℕ → ℕ → Window := fun l n k => exhauster (D l n) k
  have hVd : V = fun l n k => exhauster (D l n) k := rfl
  have hexD : ∀ l n, Exhausts (D l n) (V l n) := fun l n => exhausts_of (hDc l n) (h0D l n)
  have h0V : ∀ l n k, 0 ∈ points (V l n k) := fun l n k => ((hexD l n).1 k).1.1
  have hcV : ∀ l n k, IsCompact (closure (points (V l n k))) := fun l n k =>
    ((hexD l n).1 k).1.2.2.1
  have hVD : ∀ l n k, closure (points (V l n k)) ⊆ points (D l n) := fun l n k =>
    ((hexD l n).1 k).1.2.2.2
  have hVU : ∀ l n k, closure (points (V l n k)) ⊆ points (Uw l) := fun l n k =>
    (hVD l n k).trans (hDU l n)
  have hVexit : ∀ l n k, exitWindow (V l n k) (Uw l) := fun l n k =>
    ⟨h0V l n k, ((hexD l n).1 k).1.2.1, hcV l n k, hVU l n k⟩
  have hNex : ∀ l n k, ∃ N, insideCompactly (V l n (k+1)) (exhauster (Uw l) N) := by
    intro l n k
    have hsub : closure (points (V l n (k+1))) ⊆ ⋃ N, points (exhauster (Uw l) N) := by
      rw [(hexU l).2]
      exact hVU l n (k+1)
    obtain ⟨N, hN⟩ := (hcV l n (k+1)).elim_directed_cover (fun N => points (exhauster (Uw l) N))
      (fun N => (exhauster (Uw l) N).isOpen) hsub (monotone_nat_of_le_succ
        (f := fun N => points (exhauster (Uw l) N)) fun N =>
          subset_closure.trans ((hexU l).1 N).2.2).directed_le
    exact ⟨N, hcV l n (k+1), hN⟩
  choose N hN using hNex
  have hVN : ∀ l n k, points (V l n k) ⊆ points (exhauster (Uw l) (N l n k)) := fun l n k =>
    (subset_closure.trans ((hexD l n).1 k).2.2).trans (subset_closure.trans (hN l n k).2)
  have hbw := fun l n k => branch_window (Uw l) (mm l) (hpd l) (V l n k) (V l n (k+1))
    (hVexit l n k) (hVexit l n (k+1)) ((hexD l n).1 k).2
  choose G hGm hGlevel hGentr hGplane using hbw
  -- the plane
  have hk2 : flowing 2 := (N34_3.Parameters 2 (by norm_num) le_rfl).1
  have hgood2 : s2.good := PlaneTurn.flow_good hk2
  have hrs : 0 < s2.r := N21_2.seed_r_pos hgood2
  have hper : s2.r = period 2 := (N34_3.Parameters 2 (by norm_num) le_rfl).2.2.1
  let Pl : Measure PlaneField := (Background.plane (period 2)).law
  have hPl : Pl = (Background.plane (period 2)).law := rfl
  have : IsProbabilityMeasure Pl := by
    have hlaw : Pl = (wpField s2.r).map ModField.rep := by
      rw [hPl, ← hper]
      exact N28_3.plane_background_law hgood2
    have : IsProbabilityMeasure (wpField s2.r) := (N21_2.wpField_isWP s2 hgood2).1
    rw [hlaw]
    exact (Measure.isProbabilityMeasure_map_iff (N21_2.measurable_rep hrs).aemeasurable).2
      inferInstance
  obtain ⟨zs, hzd, hzi, hze⟩ := N35_1.exists_seeds hzzinj
  obtain ⟨L, X, hL, hXD, horder⟩ := entrance_order @IGBlueprint.n32_2 @IGBlueprint.n34_5 zs
    ⟨hzd, hzi⟩ (fun l => 2*l) (fun i j h => by
      change 2*i = 2*j at h
      omega)
  let p := ordinaryInversion 2
  have hpdef : p = ordinaryInversion 2 := rfl
  have hp : p.good := good_inversion
  have hpr : p.r = s2.r := inversion_r
  have hσ : p.σ = -s2.σ := inversion_sigma
  let Dd : PlaneField → WPField p.r := fun x => invertedField p (reduceField p.r (moveField ⊤ 0 0 x))
  have hDdd : Dd = fun x => invertedField p (reduceField p.r (moveField ⊤ 0 0 x)) := rfl
  let F : PlaneField → PlaneField := fun x => (reduceField p.r (moveField ⊤ 0 0 x)).rep
  have hF : F = fun x => (reduceField p.r (moveField ⊤ 0 0 x)).rep := rfl
  have hXm : AEMeasurable X Pl := hXD.1.fst
  have hmove : ∀ x : PlaneField, moveField ⊤ 0 0 x = x := N34_3.moveField_zero_zero
  have hFx : ∀ x, reduceField p.r (F x) = reduceField p.r x := fun x => by
    simp only [hF, hmove]
    exact N21_2.reduce_rep (N21_2.seed_r_pos hp) _
  have hinv : ∀ᵐ x ∂Pl, reduceField p.r (restrictField deletedPlane (Dd x).rep)
      = reduceField p.r (pullAdd deletedPlane (fun z => z⁻¹) (fun _ => p.σ*π) (-(F x))) := by
    have hlawr : Pl.map (reduceField p.r) = wpField p.r := by
      have hlaw : Pl = (wpField s2.r).map ModField.rep := by
        rw [hPl, ← hper]
        exact N28_3.plane_background_law hgood2
      rw [hlaw, hpr, Measure.map_map (show Measurable (reduceField (U := ⊤) s2.r) from
        fun _ h => h) (N21_2.measurable_rep hrs)]
      have : (reduceField (U := ⊤) s2.r ∘ ModField.rep) = id :=
        funext (N21_2.reduce_rep hrs)
      rw [this, Measure.map_id]
    have h := ae_inverted p hp
    rw [← hlawr] at h
    have hred : Measurable (reduceField (U := (⊤ : IGBlueprint.Window)) p.r) := fun _ h => h
    filter_upwards [ae_of_ae_map hred.aemeasurable h] with x hx
    simp only [hDdd, hF, hmove]
    exact hx
  have hXq : ∀ᵐ q ∂entrance p, q.1 ∈ N20_0.planeCont ∧ Tendsto q.1.η atBot (𝓝 0) := by
    have hgen : ∀ᵐ q ∂entrance p, q.1.generated :=
      (N24_5.isEntrance hp).2.2.1.mono fun q hq t => (hq.2 t).1
    filter_upwards [entrance_planeCont p hp, hgen] with q h1 h2
    exact ⟨h1, (h2 0).1⟩
  have hXP : ∀ᵐ x ∂Pl, X x ∈ N20_0.planeCont ∧ Tendsto (X x).η atBot (𝓝 0) := by
    have h := hXq
    rw [← hXD.2] at h
    exact ae_of_ae_map hXD.1 h
  have hXr : ∀ᵐ x ∂Pl, Continuous (X x).η ∧ Tendsto (X x).η atBot (𝓝 0) :=
    hXP.mono fun x hx => ⟨hx.1.1.2, hx.2⟩
  -- the stopped lines on the plane
  let Ob : ℕ → ℕ → PlaneField → ℕ → Curve := fun l n x k => planeB 1 (zz l) (G l n k) x
  have hOb : Ob = fun l n x k => planeB 1 (zz l) (G l n k) x := rfl
  have hObm : ∀ l n, Measurable (Ob l n) := fun l n =>
    measurable_pi_iff.2 fun k => measurable_planeB one_ne_zero _ (hGm l n k)
  have hpl : ∀ l n, ∀ᵐ x ∂Pl, ∃ e : PlaneRay, e ∈ planeCont ∧ (∀ T, e.canonicalTo T) ∧
      e.generated ∧ (∀ j, L x (2*l) j = e.exitRay (exhauster ⊤ j)) ∧
      ∀ k, Ob l n x k = e.exitPath (V l n k) := by
    intro l n
    have hY := hL (2*l)
    rw [hze] at hY
    have h := plane_branch one_pos hY (V l n) (fun k => V l n (k+1)) (h0V l n) (hcV l n) (G l n)
      (fun k => hGplane l n k)
    simp only [shrink_one] at h
    exact h
  have hrec : ∀ i j n : ℕ, i ≠ j →
      ∃ H : (ℕ → Curve) × (ℕ → Curve) → Bool, Measurable H ∧
      ∀ᵐ x ∂Pl, ((∃ s, (X x).η s = (zz i)⁻¹) ∨ ∃ s, (X x).η s = (zz j)⁻¹) →
        (Ob i n x, Ob j n x) ∈
          {y : (ℕ → Curve) × (ℕ → Curve) | Stays y.1 (Kl i n) ∧ Stays y.2 (Kl j n)} →
        (H (Ob i n x, Ob j n x) = true ↔ Bef (X x).η (zz i)⁻¹ (zz j)⁻¹) := by
    intro i j n hij
    refine recover_bef hXm (hzz0 _) (hzz0 _) ((hObm i n).prodMk (hObm j n))
      (((measurableSet_stays (hKlc i n)).preimage measurable_fst).inter
        ((measurableSet_stays (hKlc j n)).preimage measurable_snd)) ?_ hXr
    refine ⟨fun x => (∃ e : PlaneRay, e ∈ planeCont ∧ (∀ T, e.canonicalTo T) ∧
        e.generated ∧ (∀ k, L x (2*i) k = e.exitRay (exhauster ⊤ k)) ∧
        ∀ k, Ob i n x k = e.exitPath (V i n k)) ∧
      (∃ e : PlaneRay, e ∈ planeCont ∧ (∀ T, e.canonicalTo T) ∧
        e.generated ∧ (∀ k, L x (2*j) k = e.exitRay (exhauster ⊤ k)) ∧
        ∀ k, Ob j n x k = e.exitPath (V j n k)) ∧
      ∀ i' j' : ℕ, i' ≠ j' →
        (((∃ s, (X x).η s = (zs (2*i'))⁻¹) ∨ ∃ s, (X x).η s = (zs (2*j'))⁻¹) →
          (port 2 (π/2) zs (L x) (2*i') (2*j') = 0 ↔
            ∃ s, (X x).η s = (zs (2*i'))⁻¹ ∧ ∀ t ≤ s, (X x).η t ≠ (zs (2*j'))⁻¹)), ?_, ?_⟩
    · filter_upwards [hpl i n, hpl j n, horder] with x h1 h2 h3
      exact ⟨h1, h2, fun i' j' hij' => (h3 i' j' hij').2⟩
    · rintro x y ⟨⟨e1, c1, can1, g1, s1, o1⟩, ⟨f1, c1', can1', g1', s1', o1'⟩, ox⟩
        ⟨⟨e2, c2, can2, g2, s2', o2⟩, ⟨f2, c2', can2', g2', s2'', o2'⟩, oy⟩ hS hxy hvx hvy
      have hxy1 : Ob i n x = Ob i n y := (Prod.ext_iff.1 hxy).1
      have hxy2 : Ob j n x = Ob j n y := (Prod.ext_iff.1 hxy).2
      have hst1 := stays_exhaust g1 (hexD i n) (hKlc i n) (hKD i n) (h0K i n)
        (fun k u hu => hS.1 k u (by
          change u ∈ (Ob i n x k).finiteTrace
          rwa [o1 k]))
      have hst2 := stays_exhaust g1' (hexD j n) (hKlc j n) (hKD j n) (h0K j n)
        (fun k u hu => hS.2 k u (by
          change u ∈ (Ob j n x k).finiteTrace
          rwa [o1' k]))
      have he1 := same_of_exitPaths c1 c2 can1 can2 (V i n) hst1
        (fun k => by rw [← o1 k, ← o2 k, hxy1])
      have he2 := same_of_exitPaths c1' c2' can1' can2' (V j n) hst2
        (fun k => by rw [← o1' k, ← o2' k, hxy2])
      obtain ⟨n', hn'⟩ := he2.2
      have hport : port 2 (π/2) zs (L y) (2*i) (2*j) = port 2 (π/2) zs (L x) (2*i) (2*j) :=
        port_of_same 2 (π/2) zs (L x) (L y) (2*i) (2*j) e1 e2 f1 f2 s1 s2' s1' s2''
          he1.1 n' he2.1 hn'
      have hox := ox i j hij
      have hoy := oy i j hij
      rw [hze, hze] at hox hoy
      rw [← hox hvx, ← hoy hvy, hport]
  have hH : ∀ q : ℕ × ℕ × ℕ, ∃ H : (ℕ → Curve) × (ℕ → Curve) → Bool, Measurable H ∧
      (q.1 ≠ q.2.1 →
      ∀ᵐ x ∂Pl, ((∃ s, (X x).η s = (zz q.1)⁻¹) ∨ ∃ s, (X x).η s = (zz q.2.1)⁻¹) →
        Stays (Ob q.1 q.2.2 x) (Kl q.1 q.2.2) → Stays (Ob q.2.1 q.2.2 x) (Kl q.2.1 q.2.2) →
        (H (Ob q.1 q.2.2 x, Ob q.2.1 q.2.2 x) = true ↔
          Bef (X x).η (zz q.1)⁻¹ (zz q.2.1)⁻¹)) := by
    intro q
    by_cases hq : q.1 = q.2.1
    · exact ⟨fun _ => true, measurable_const, fun h => absurd hq h⟩
    obtain ⟨H, hHm, h⟩ := hrec q.1 q.2.1 q.2.2 hq
    refine ⟨H, hHm, fun _ => ?_⟩
    filter_upwards [h] with x hx hv h1 h2
    exact hx hv ⟨h1, h2⟩
  choose H hHm hH using hH
  -- the reading
  let rB : ℕ → ℕ → (ℕ → OpenPath) → ℕ → Curve := fun l n Y k => readB 1 (w l) (N l n k) (V l n k) (Y l)
  have hrB : rB = fun l n Y k => readB 1 (w l) (N l n k) (V l n k) (Y l) := rfl
  refine ⟨fun Y i j => ∃ n : ℕ, Stays (rB i n Y) (Kl i n) ∧ Stays (rB j n Y) (Kl j n) ∧
    H (i,j,n) (rB i n Y, rB j n Y) = true, fun C hC => ?_⟩
  have hv := hC.1
  have hlaw := hC.2.1
  -- the windows of the inverted domain
  let c0 : ℝ := shift351 θ
  have hc0 : c0 = shift351 θ := rfl
  let nu0 := nu a m c0
  have hnu0 : nu0 = nu a m c0 := rfl
  have hprop0 : properData (Dt U a) nu0 := hprop c0
  have hdisk : ∀ M : ℕ, ∃ Aw : Window, Aw ≤ Dt U a ∧
      closure (points (E M)) ⊆ points Aw ∧
      ∀ Mset : Set (PlaneCode × Fld Aw), MeasurableSet Mset →
        (∀ᵐ q ∂entrance p, ∀ (j : ℤ) (g : PlaneField), reduceField p.r g = q.2 →
          (encodePlane ((liftRay q.1 j).exitRay (E M)), restrictDist Aw g) ∈ Mset) →
        ∀ J : Measure (ExitPair (Dt U a)), ExitPrescription p nu0 (E M) J →
          ∀ᵐ x ∂J, (encodePlane x.1, restrictDist Aw x.2) ∈ Mset := fun M =>
    disk_of_plane p hp (Dt U a) (E M) nu0 hprop0 (hex.1 M).1
  choose Aw hAd hAV htr using hdisk
  have hn := n22_1 p (Dt U a) nu0 hp hprop0
  have hmax : Maximal p (Dt U a) nu0 E (maximal p (Dt U a) nu0) :=
    Classical.epsilon_spec (hn.2.2.1 _ hex).exists
  obtain ⟨-, -, hlevel⟩ := hmax
  have hpres : ∀ M, ExitPrescription p nu0 (E M) (exitJoint p nu0 (E M) (Dt U a)) :=
    fun M => Classical.epsilon_spec (hn.1 _ (hex.1 M).1).1.exists
  let cc := shift351 θ + θ * s2.σ
  have hcc : cc = shift351 θ + θ * s2.σ := rfl
  let T : ∀ (l n k M : ℕ), Fld (Aw M) → ModField (V l n (k+1)) s2.r := fun l n k M => localOf s2.r (Aw M) (V l n (k+1)) (fun u => (u + w l - a)⁻¹) cc
  have hT : T = fun l n k M => localOf s2.r (Aw M) (V l n (k+1)) (fun u => (u + w l - a)⁻¹) cc := rfl
  have hOD : ∀ l n k, ∀ u ∈ points (V l n k),
      u + w l ≠ a ∧ (u + w l - a)⁻¹ ∈ points (E (n + n0 l + 1)) := fun l n k u hu => by
    have h := hVD l n k (subset_closure hu)
    rwa [hptD] at h
  have hO : ∀ l n k, ∀ u ∈ points (V l n k), u + w l - a ≠ 0 := fun l n k u hu =>
    sub_ne_zero.2 (hOD l n k u hu).1
  have hdf := fun l n k => inv_facts (a := a) (w := w l) (hO l n (k+1))
  have hOA : ∀ l n k M, n + n0 l + 1 ≤ M →
      MapsTo (fun u => (u + w l - a)⁻¹) (points (V l n (k+1))) (points (Aw M)) :=
    fun l n k M hM u hu => hAV M (subset_closure (hEm hM (hOD l n (k+1) u hu).2))
  have hTm : ∀ l n k M, n + n0 l + 1 ≤ M → Measurable (T l n k M) := fun l n k M hM =>
    measurable_localOf _ _ (hdf l n k).1 (hdf l n k).2 (hOA l n k M hM)
  let Bd : ∀ (l n M : ℕ), Fld (Aw M) → ℕ → Curve := fun l n M h k => (G l n k (T l n k M h)).map (dilation (1:ℝ)⁻¹)
  have hBd : Bd = fun l n M h k => (G l n k (T l n k M h)).map (dilation (1:ℝ)⁻¹) := rfl
  have hBdm : ∀ l n M, n + n0 l + 1 ≤ M → Measurable (Bd l n M) := fun l n M hM =>
    measurable_pi_iff.2 fun k =>
      (N61_1.measurable_cmap (N61_1.continuous_dilation (inv_ne_zero one_ne_zero))).comp
        ((hGm l n k).comp (hTm l n k M hM))
  let M0 : ℕ × ℕ × ℕ → ℕ := fun q => max (q.2.2 + n0 q.1 + 1) (q.2.2 + n0 q.2.1 + 1)
  have hM0 : M0 = fun q => max (q.2.2 + n0 q.1 + 1) (q.2.2 + n0 q.2.1 + 1) := rfl
  -- the good set of a level
  let Good : ∀ (q : ℕ × ℕ × ℕ) (M : ℕ), Set (PlaneCode × Fld (Aw M)) := fun q M =>
    {y | Stays (Bd q.1 q.2.2 M y.2) (Kl q.1 q.2.2) →
      Stays (Bd q.2.1 q.2.2 M y.2) (Kl q.2.1 q.2.2) →
      ((∃ s, (decodePlane y.1).η s = (zz q.1)⁻¹) ∨
        ∃ s, (decodePlane y.1).η s = (zz q.2.1)⁻¹) →
      Continuous (decodePlane y.1).η → Tendsto (decodePlane y.1).η atBot (𝓝 0) →
      (H q (Bd q.1 q.2.2 M y.2, Bd q.2.1 q.2.2 M y.2) = true ↔
        Bef (decodePlane y.1).η (zz q.1)⁻¹ (zz q.2.1)⁻¹)}
  have hGoodd : Good = fun q M =>
    {y | Stays (Bd q.1 q.2.2 M y.2) (Kl q.1 q.2.2) →
      Stays (Bd q.2.1 q.2.2 M y.2) (Kl q.2.1 q.2.2) →
      ((∃ s, (decodePlane y.1).η s = (zz q.1)⁻¹) ∨
        ∃ s, (decodePlane y.1).η s = (zz q.2.1)⁻¹) →
      Continuous (decodePlane y.1).η → Tendsto (decodePlane y.1).η atBot (𝓝 0) →
      (H q (Bd q.1 q.2.2 M y.2, Bd q.2.1 q.2.2 M y.2) = true ↔
        Bef (decodePlane y.1).η (zz q.1)⁻¹ (zz q.2.1)⁻¹)} := rfl
  have hgoodae : ∀ q : ℕ × ℕ × ℕ, q.1 ≠ q.2.1 → ∀ M, M0 q ≤ M →
      ∀ᵐ y ∂maximal p (Dt U a) nu0, (encodePlane (y.1 M), restrictDist (Aw M) y.2)
        ∈ Good q M ∧ y.1 M ∈ N20_0.planeCont := by
    intro q hq M hM
    have hM1 : q.2.2 + n0 q.1 + 1 ≤ M := (le_max_left _ _).trans hM
    have hM2 : q.2.2 + n0 q.2.1 + 1 ≤ M := (le_max_right _ _).trans hM
    -- a measurable set inside the good set
    let G0 : Set (PlaneCode × Fld (Aw M)) := {y |
      Stays (Bd q.1 q.2.2 M y.2) (Kl q.1 q.2.2) →
      Stays (Bd q.2.1 q.2.2 M y.2) (Kl q.2.1 q.2.2) →
      ((∃ r : ℚ, Passed (decodePlane y.1).η (zz q.1)⁻¹ r) ∨
        ∃ r : ℚ, Passed (decodePlane y.1).η (zz q.2.1)⁻¹ r) →
      (H q (Bd q.1 q.2.2 M y.2, Bd q.2.1 q.2.2 M y.2) = true ↔
        Bef (decodePlane y.1).η (zz q.1)⁻¹ (zz q.2.1)⁻¹)}
    have hG0 : G0 = {y |
      Stays (Bd q.1 q.2.2 M y.2) (Kl q.1 q.2.2) →
      Stays (Bd q.2.1 q.2.2 M y.2) (Kl q.2.1 q.2.2) →
      ((∃ r : ℚ, Passed (decodePlane y.1).η (zz q.1)⁻¹ r) ∨
        ∃ r : ℚ, Passed (decodePlane y.1).η (zz q.2.1)⁻¹ r) →
      (H q (Bd q.1 q.2.2 M y.2, Bd q.2.1 q.2.2 M y.2) = true ↔
        Bef (decodePlane y.1).η (zz q.1)⁻¹ (zz q.2.1)⁻¹)} := rfl
    have hG0m : MeasurableSet G0 := by
      have hη : ∀ t : ℝ, Measurable fun y : PlaneCode × Fld (Aw M) => (decodePlane y.1).η t :=
        fun t => (measurable_code_eta t).comp measurable_fst
      have h1 : MeasurableSet {y : PlaneCode × Fld (Aw M) |
          Stays (Bd q.1 q.2.2 M y.2) (Kl q.1 q.2.2)} :=
        (measurableSet_stays (hKlc _ _)).preimage ((hBdm _ _ M hM1).comp measurable_snd)
      have h2 : MeasurableSet {y : PlaneCode × Fld (Aw M) |
          Stays (Bd q.2.1 q.2.2 M y.2) (Kl q.2.1 q.2.2)} :=
        (measurableSet_stays (hKlc _ _)).preimage ((hBdm _ _ M hM2).comp measurable_snd)
      have h3 := (measurableSet_visits hη (zz q.1)⁻¹).union
        (measurableSet_visits hη (zz q.2.1)⁻¹)
      have h4 : MeasurableSet {y : PlaneCode × Fld (Aw M) |
          H q (Bd q.1 q.2.2 M y.2, Bd q.2.1 q.2.2 M y.2) = true} :=
        ((hHm q).comp (((hBdm _ _ M hM1).comp measurable_snd).prodMk
          ((hBdm _ _ M hM2).comp measurable_snd))) (measurableSet_singleton true)
      have h5 := measurableSet_bef hη (zz q.1)⁻¹ (zz q.2.1)⁻¹
      exact measurableSet_setOfPred.2 ((measurableSet_setOfPred.1 h1).imp
        ((measurableSet_setOfPred.1 h2).imp ((measurableSet_setOfPred.1 h3).imp
          ((measurableSet_setOfPred.1 h4).iff (measurableSet_setOfPred.1 h5)))))
    -- on the plane
    have hplane : ∀ᵐ x ∂Pl, (encodePlane (X x), restrictDist (Aw M) (Dd x).rep) ∈ G0 := by
      filter_upwards [hH q hq, hinv, hXP] with x h1 h2 h3
      have hB : ∀ l, q.2.2 + n0 l + 1 ≤ M →
          Bd l q.2.2 M (restrictDist (Aw M) (Dd x).rep) = Ob l q.2.2 x := by
        intro l hl
        funext k
        have hloc : T l q.2.2 k M (restrictDist (Aw M) (Dd x).rep)
            = reduceField s2.r (restrictField (V l q.2.2 (k+1)) (blow 1 (zz l) x)) := by
          refine pl_local (σ := p.σ) ?_ (hO l q.2.2 (k+1)) (hOA l q.2.2 k M hl) (Dd x).rep (F x) x
            (by rw [← hpr]; exact hFx x) (by rw [← hpr]; exact h2)
          have hsf : s2.σ = chi 2 := rfl
          rw [hσ, hcc]
          unfold shift351
          rw [hsf]
          ring
        simp only [hBd, hOb, planeB, hloc]
        rfl
      intro ha1 ha2 hvis
      rw [hB _ hM1] at ha1
      rw [hB _ hM2] at ha2
      rw [hB _ hM1, hB _ hM2]
      rw [decodePlane_encode h3.1] at hvis ⊢
      rw [passed_exists h3.1.1.2 h3.2 (hzz0 _), passed_exists h3.1.1.2 h3.2 (hzz0 _)] at hvis
      exact h1 hvis ha1 ha2
    have hentr : ∀ᵐ x ∂entrance p, (encodePlane x.1, restrictDist (Aw M) x.2.rep) ∈ G0 := by
      have hm : Measurable (fun x : PlaneRay × WPField p.r =>
          (encodePlane x.1, restrictDist (Aw M) x.2.rep)) :=
        (N21_2.measurable_encodePlane.comp measurable_fst).prodMk
          ((measurable_restrictTop (Aw M)).comp
            ((N21_2.measurable_rep (N21_2.seed_r_pos hp)).comp measurable_snd))
      rw [← hXD.2, ae_map_iff hXD.1 (hG0m.preimage hm)]
      exact hplane
    have hJ := htr M _ hG0m (by
      filter_upwards [hentr, hXq] with x hx hxc j g hg
      have hTg : ∀ l, q.2.2 + n0 l + 1 ≤ M → Bd l q.2.2 M (restrictDist (Aw M) g)
          = Bd l q.2.2 M (restrictDist (Aw M) x.2.rep) := by
        intro l hl
        funext k
        have h : T l q.2.2 k M (restrictDist (Aw M) g)
            = T l q.2.2 k M (restrictDist (Aw M) x.2.rep) := by
          refine localOf_congr _ _ (hdf l q.2.2 k).1 (hdf l q.2.2 k).2 (hOA l q.2.2 k M hl) ?_
          rw [← restrictQuot_reduce, ← restrictQuot_reduce]
          congr 1
          rw [← hpr]
          exact hg.trans (N21_2.reduce_rep (N21_2.seed_r_pos hp) x.2).symm
        simp only [hBd, h]
      have hec : liftRay x.1 j ∈ N20_0.planeCont := liftRay_cont hxc.1 j
      have he0 : Tendsto (liftRay x.1 j).η atBot (𝓝 0) := hxc.2
      let y := (liftRay x.1 j).exitRay (E M)
      have hy : y = (liftRay x.1 j).exitRay (E M) := rfl
      have hyc : y ∈ N20_0.planeCont := N27_5.exitRay_mem_planeCont hec _
      let τ := (liftRay x.1 j).exitTime (E M)
      have hτ : τ = (liftRay x.1 j).exitTime (E M) := rfl
      have hyη : y.η = fun t => x.1.η (min τ t) := rfl
      have hy0 : Tendsto y.η atBot (𝓝 0) := tendsto_absolute he0 _
      intro ha1 ha2 hvis
      dsimp only at ha1 ha2
      rw [hTg _ hM1] at ha1
      rw [hTg _ hM2] at ha2
      dsimp only
      rw [hTg _ hM1, hTg _ hM2]
      rw [decodePlane_encode hyc] at hvis ⊢
      rw [passed_exists hyc.1.2 hy0 (hzz0 _), passed_exists hyc.1.2 hy0 (hzz0 _), hyη] at hvis
      have hvis' : (∃ s, x.1.η s = (zz q.1)⁻¹) ∨ ∃ s, x.1.η s = (zz q.2.1)⁻¹ :=
        hvis.imp (fun ⟨s, hs⟩ => ⟨min τ s, hs⟩) (fun ⟨s, hs⟩ => ⟨min τ s, hs⟩)
      have h := hx ha1 ha2 (by
        dsimp only
        rw [decodePlane_encode hxc.1, passed_exists hxc.1.1.2 hxc.2 (hzz0 _),
          passed_exists hxc.1.1.2 hxc.2 (hzz0 _)]
        exact hvis')
      dsimp only at h
      rw [decodePlane_encode hxc.1] at h
      rw [h, bef_iff hyc.1.2 hy0 (hzz0 _) (hzz0 _), bef_iff hxc.1.1.2 hxc.2 (hzz0 _) (hzz0 _),
        hyη]
      exact (before_stop hvis).symm) _ (hpres M)
    have hreg : ∀ᵐ x ∂exitJoint p nu0 (E M) (Dt U a),
        (encodePlane x.1, restrictDist (Aw M) x.2) ∈ Good q M ∧ x.1 ∈ N20_0.planeCont := by
      filter_upwards [hJ, N22_1.exit_continuous (hpres M)] with y h1 h3
      refine ⟨fun ha1 ha2 hvis hc h0 => h1 ha1 ha2 ?_, h3⟩
      exact hvis.imp (passed_exists hc h0 (hzz0 _)).2 (passed_exists hc h0 (hzz0 _)).2
    rw [← (hlevel M).2] at hreg
    exact ae_of_ae_map (hlevel M).1 hreg
  have hview : ∀ᵐ x ∂P, ∀ q : ℕ × ℕ × ℕ, q.1 ≠ q.2.1 → ∀ M, M0 q ≤ M →
      (encodePlane (C.growth x M), restrictDist (Aw M) (C.inv x)) ∈ Good q M ∧
      C.growth x M ∈ N20_0.planeCont := by
    refine ae_all_iff.2 fun q => eventually_imp_distrib_left.2 fun hq => ?_
    refine ae_all_iff.2 fun M => eventually_imp_distrib_left.2 fun hM => ?_
    have h := hgoodae q hq M hM
    rw [← hlaw.2] at h
    exact ae_of_ae_map hlaw.1 h
  -- the lines of the view
  have hGview : ∀ l n k, ∀ᵐ x ∂P,
      (C.sample.extra x l (N l n k)).exitPath (V l n k) =
        G l n k (reduceField s2.r (restrictField (V l n (k+1))
          (moveField (Uw l) (w l) (θ * s2.σ) (C.sample.field x)))) := by
    intro l n k
    have h := hGlevel l n k (N l n k) (hN l n k)
    have hl := (extra_law C.sample hv l).2
    change HasLawOn P _ (maximal s2 (Uw l) (mm l)) at hl
    rw [← hl.2] at h
    exact ae_of_ae_map hl.1 h
  have hex_reg : ∀ l, ∀ᵐ x ∂P, ∀ j, (C.sample.extra x l j).stoppedAt (exhauster (Uw l) j) ∧
      (C.sample.extra x l j).admissibleTo
        ((C.sample.extra x l j).exitTime (exhauster (Uw l) j)) := fun l => by
    have hl := (extra_law C.sample hv l).2
    change HasLawOn P _ (maximal s2 (Uw l) (mm l)) at hl
    exact stop_regular hgood2 (hpd l) (hexU l) hl
  filter_upwards [hview, hgrowlaw c0 hlaw, hC.2.2,
    ae_all_iff.2 fun l => ae_all_iff.2 fun n => ae_all_iff.2 fun k => hGview l n k,
    ae_all_iff.2 hex_reg] with x hx hgrow hrel hG hxe i j hij hOi hOj hvis
  obtain ⟨hcons, hadm⟩ := hgrow
  obtain ⟨hmono, hat, -⟩ := hrays _ hcons hadm
  have hreg : ∀ M, Continuous (C.growth x M).η ∧ Tendsto (C.growth x M).η atBot (𝓝 0) ∧
      (∀ t, (C.growth x M).η t
        = (C.growth x M).η (min (Ray.endTime (Dt U a) (C.growth x) M) t)) := fun M => by
    have h := stopped_facts (hcons M).1 (hadm M)
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  let Y := C.sample.additional w x
  have hY : Y = C.sample.additional w x := rfl
  -- the observed lines
  have hobs : ∀ l n k, rB l n Y k = (C.sample.extra x l (N l n k)).exitPath (V l n k) ∧
      (C.sample.extra x l (N l n k)).exitTime (V l n k)
        ≤ (C.sample.extra x l (N l n k)).exitTime (exhauster (Uw l) (N l n k)) := by
    intro l n k
    have hr := hxe l (N l n k)
    have hf := stopped_facts hr.1 hr.2
    have h := readB_eq (R := 1) (e := C.sample.extra x l (N l n k)) (w := w l) (N := N l n k)
      (V := V l n k) (W := exhauster (Uw l) (N l n k)) (Y := Y l) rfl (h0V l n k)
      ((hexU l).1 (N l n k)).1.1 (hVN l n k) hf.1 hf.2.1 hf.2.2.1
    rw [map_dil_one] at h
    exact h
  have hdiskB : ∀ l n M, n + n0 l + 1 ≤ M → rB l n Y = Bd l n M (restrictDist (Aw M) (C.inv x)) := by
    intro l n M hM
    funext k
    have hOU : V l n (k+1) ≤ Uw l := fun u hu => hVU l n (k+1) (subset_closure hu)
    have hloc : T l n k M (restrictDist (Aw M) (C.inv x))
        = reduceField s2.r (restrictField (V l n (k+1))
            (moveField (Uw l) (w l) (θ * s2.σ) (C.sample.field x))) :=
      dom_local (a := a) (U := U) hop (V := Uw l) (A := Aw M) (O := V l n (k+1)) (w := w l)
        (r := s2.r) (s := shift351 θ) (c := θ * s2.σ) (hAd M) hOU
        (fun u hu => (hptU l u).1 hu) (hO l n (k+1)) (hOA l n k M hM)
        (C.sample.field x) (C.inv x) hrel
    rw [(hobs l n k).1, hG l n k]
    simp only [hBd, hloc, map_dil_one]
  have hstays : ∀ l n, (∃ K : Set ℂ, IsCompact K ∧ K ⊆ points (E n) ∧
      ∀ j, ∀ v ∈ (Y l j).finiteTrace, v ≠ a ∧ push a v ∈ K) → Stays (rB l n Y) (Kl l n) := by
    rintro l n ⟨K, -, hK, h⟩ k u hu
    rw [(hobs l n k).1] at hu
    have hr := hxe l (N l n k)
    have hf := stopped_facts hr.1 hr.2
    have huW : u ∈ ((C.sample.extra x l (N l n k)).exitPath
        (exhauster (Uw l) (N l n k))).finiteTrace := by
      change u ∈ ((C.sample.extra x l (N l n k)).prefixTo _).finiteTrace at hu ⊢
      rw [finiteTrace_prefix hf.1 hf.2.1] at hu ⊢
      exact N21_3.trace_mono _ (hobs l n k).2 hu
    have h' := h (N l n k) (u + w l) (by
      change u + w l ∈ (((C.sample.extra x l (N l n k)).exitPath
        (exhauster (Uw l) (N l n k))).map (translate (w l))).finiteTrace
      rw [N8_2Cap.finiteTrace_translate]
      exact ⟨u, huW, rfl⟩)
    exact ⟨h'.1, subset_closure (hEm (Nat.le_add_right _ _) (hK h'.2))⟩
  have hkey : ∀ n M : ℕ, M0 (i,j,n) ≤ M →
      Stays (rB i n Y) (Kl i n) → Stays (rB j n Y) (Kl j n) →
      ((∃ s, (C.growth x M).η s = (zz i)⁻¹) ∨ ∃ s, (C.growth x M).η s = (zz j)⁻¹) →
      (H (i,j,n) (rB i n Y, rB j n Y) = true ↔ Bef (C.growth x M).η (zz i)⁻¹ (zz j)⁻¹) := by
    intro n M hM ha1 ha2 hv'
    have e1 := hdiskB i n M ((le_max_left _ _).trans hM)
    have e2 := hdiskB j n M ((le_max_right _ _).trans hM)
    obtain ⟨hgood, hpc⟩ := hx (i,j,n) hij M hM
    rw [e1] at ha1
    rw [e2] at ha2
    rw [e1, e2]
    have h := hgood ha1 ha2
    dsimp only at h
    rw [decodePlane_encode hpc] at h
    exact h hv' (hreg M).1 (hreg M).2.1
  -- the two lines lie in one window
  obtain ⟨Ki, hKic, hKid, hKi⟩ := hOi
  obtain ⟨Kj, hKjc, hKjd, hKj⟩ := hOj
  obtain ⟨n1, hn1⟩ : ∃ n, Ki ∪ Kj ⊆ points (E n) := by
    refine (hKic.union hKjc).elim_directed_cover (fun n => points (E n)) (fun n => (E n).isOpen)
      ?_ hEm.directed_le
    rw [hex.2, hDt]
    exact union_subset hKid hKjd
  refine first_of_bef (fun n k h => (hmono n k h).1) hat hreg (hzz0 i) (hzz0 j) hvis ?_ ?_
  · rintro ⟨n, ha1, ha2, ha3⟩ M1
    refine ⟨max M1 (M0 (i,j,n)), le_max_left _ _, fun hv' => ?_⟩
    exact (hkey n _ (le_max_right _ _) ha1 ha2 hv').1 ha3
  · intro M1 hall
    have ha1 := hstays i n1 ⟨Ki, hKic, subset_union_left.trans hn1, hKi⟩
    have ha2 := hstays j n1 ⟨Kj, hKjc, subset_union_right.trans hn1, hKj⟩
    obtain ⟨hv', hb⟩ := hall (max M1 (M0 (i,j,n1))) (le_max_left _ _)
    exact ⟨n1, ha1, ha2, (hkey n1 _ (le_max_right _ _) ha1 ha2 hv').2 hb⟩

end IGBlueprint.Lib.P6b
