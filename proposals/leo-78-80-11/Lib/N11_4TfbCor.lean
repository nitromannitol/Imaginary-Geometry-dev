import IGBlueprint.Lib.N11_4TfbTop
import IGBlueprint.Lib.N7_3FinFld

/-! # Node 11.4, the middle comparison: the Borel core of three gates

`coreStep`: **`CoreStep`**. The chart scaled at a fixed inner point is a Borel function of the parameter (`N11_4Arw.exists_borel_inner`); the inner point is the
first one of a dense sequence which lies in the common part. The chart is read as a point of `BankMap`, so that it is continuous for every
parameter; injectivity and the images of the half plane are Borel conditions there (`meas_good`). -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfg
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)
open IGBlueprint.Lib.N8_1Fin (bk fill_bk measurable_bk)
open IGBlueprint.Lib.N11_4Arw (NormalI normalI_congr exists_borel_inner)
open IGBlueprint.Lib.N11_4BorelChart (region region_eq code Reached measurable_reached Ur mem_Ur B B_open)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-! ### Good charts -/

/-- What `CoreMap` asks of a point of `BankMap`. -/
def GoodB : Set BankMap := {F | Function.Injective F} ∩ ({F | ∀ x, F x ∈ closure half} ∩ {F | ∀ x : BankDomain, (x : Sph) ∈ half → F x ∈ half})

/-- The injective maps of a compact metric space are a Borel set. -/
theorem meas_inj {X Y : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [MeasurableSpace C(X, Y)] [BorelSpace C(X, Y)] :
    MeasurableSet {F : C(X, Y) | Function.Injective F} := by
  have e : {F : C(X, Y) | Function.Injective F} = ⋂ n : ℕ, ⋃ m : ℕ, {F | ∀ x y : X, 1 / ((n : ℝ) + 1) ≤ dist x y → 1 / ((m : ℝ) + 1) ≤ dist (F x) (F y)} := by
    ext F
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hF n
      let S : Set (X × X) := {p | 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2}
      have hS : IsCompact S := (isClosed_le continuous_const continuous_dist).isCompact
      rcases S.eq_empty_or_nonempty with h0 | h0
      · exact ⟨0, fun x y h => absurd (show (x, y) ∈ S from h) (h0 ▸ notMem_empty _)⟩
      · have hc : Continuous fun p : X × X => dist (F p.1) (F p.2) := by fun_prop
        obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn h0 hc.continuousOn
        have hpos : 0 < dist (F p.1) (F p.2) := dist_pos.2 fun e => by
          have h1 : 1 / ((n : ℝ) + 1) ≤ dist p.1 p.2 := hp
          rw [hF e, dist_self] at h1
          exact absurd h1 (not_le.2 (by positivity))
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
        exact ⟨m, fun x y h => hm.le.trans (hmin (show (x, y) ∈ S from h))⟩
    · intro h x y hxy
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
      obtain ⟨m, hm⟩ := h n
      have h1 := hm x y hn.le
      rw [hxy, dist_self] at h1
      exact absurd h1 (not_le.2 (by positivity))
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => IsClosed.measurableSet ?_
  have e2 : {F : C(X, Y) | ∀ x y : X, 1 / ((n : ℝ) + 1) ≤ dist x y → 1 / ((m : ℝ) + 1) ≤ dist (F x) (F y)} =
      ⋂ (x : X) (y : X) (_ : 1 / ((n : ℝ) + 1) ≤ dist x y), {F | 1 / ((m : ℝ) + 1) ≤ dist (F x) (F y)} := by
    ext F; simp only [mem_iInter, mem_ofPred_eq]
  rw [e2]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_le continuous_const ((continuous_eval_const x).dist (continuous_eval_const y))

theorem meas_maps : MeasurableSet {F : BankMap | ∀ x : BankDomain, (x : Sph) ∈ half → F x ∈ half} := by
  let O : Set BankDomain := Subtype.val ⁻¹' half
  have hO : IsOpen O := N17_2Far.isOpen_half.preimage continuous_subtype_val
  have : LocallyCompactSpace O := hO.locallyCompactSpace
  have e : {F : BankMap | ∀ x : BankDomain, (x : Sph) ∈ half → F x ∈ half} =
      ⋂ n : ℕ, {F : BankMap | MapsTo F (Subtype.val '' compactCovering O n) half} := by
    ext F
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · rintro h n _ ⟨x, -, rfl⟩; exact h _ x.2
    · intro h x hx
      obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_compactCovering O).symm ▸ mem_univ (⟨x, hx⟩ : O))
      exact h n ⟨_, hn, rfl⟩
  rw [e]
  exact MeasurableSet.iInter fun n => (ContinuousMap.isOpen_setOfPred_mapsTo ((isCompact_compactCovering O n).image continuous_subtype_val)
    N17_2Far.isOpen_half).measurableSet

theorem meas_good : MeasurableSet GoodB := by
  refine meas_inj.inter (MeasurableSet.inter (IsClosed.measurableSet ?_) meas_maps)
  rw [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_closure.preimage (continuous_eval_const x)

theorem core_of_good {F : BankMap} (h : F ∈ GoodB) : CoreMap (fillChart F) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fill_cont F, fun u hu v hv e => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · rw [fill_at F hu, fill_at F hv] at e; exact congrArg Subtype.val (h1 e)
  · rw [fill_at F (subset_closure hu)]; exact h3 _ hu
  · rw [fill_at F hu]; exact h2 _

theorem good_of_core {f : SphereMap} (h : CoreMap f) : bk f ∈ GoodB := by
  have e : ∀ x : BankDomain, bk f x = f x := fun x => (fill_at (bk f) x.2).symm.trans (fill_bk h.cont x.2)
  refine ⟨fun x y k => Subtype.ext (h.inj x.2 y.2 ?_), fun x => ?_, fun x hx => ?_⟩
  · rw [← e, ← e]; exact k
  · rw [e]; exact h.closed x.2
  · rw [e]; exact h.maps hx

/-! ### The cut as a function of the parameter -/

section
variable {Z : Type} [MeasurableSpace Z] {g : Z → Fin 3 → Gate} {R : Set Z}

open Classical in
/-- The cut, on `R`. -/
def cutR (g : Z → Fin 3 → Gate) (R : Set Z) (z : Z) : Set Sph := if z ∈ R then cut (g z) else halfᶜ

omit [MeasurableSpace Z] in
theorem closed_cutR (hR : ∀ z ∈ R, ∀ i, ContinuousOn (g z i) withRails) (z : Z) : IsClosed (cutR g R z) := by
  unfold cutR
  split_ifs with h
  · exact closed_cut (hR z h)
  · exact N17_2Far.isOpen_half.isClosed_compl

theorem meas_cutR (mg : ∀ i, Measurable fun p : Z × ℂ => g p.1 i p.2) (mR : MeasurableSet R)
    (hR : ∀ z ∈ R, ∀ i, ContinuousOn (g z i) withRails) {V : Set Sph} (hV : IsOpen V) : MeasurableSet {z | (cutR g R z ∩ V).Nonempty} := by
  have : Nonempty transverse := ⟨⟨0, by simp [transverse, withRails]⟩⟩
  let d : ℕ → transverse := denseSeq transverse
  have hd : ∀ z ∈ R, ∀ i, (∃ w ∈ transverse, g z i w ∈ V) → ∃ n, g z i (d n) ∈ V := by
    rintro z hz i ⟨w, hw, hwV⟩
    have hc : Continuous fun x : transverse => g z i x := ((hR z hz i).mono trans_sub).domRestrict
    obtain ⟨n, hn⟩ := (denseRange_denseSeq transverse).exists_mem_open (hV.preimage hc) ⟨⟨w, hw⟩, hwV⟩
    exact ⟨n, hn⟩
  have e : {z | (cutR g R z ∩ V).Nonempty} = {_z : Z | ((halfᶜ : Set Sph) ∩ V).Nonempty} ∪ (R ∩ ⋃ i, ⋃ n, {z | g z i (d n) ∈ V}) := by
    ext z
    simp only [mem_union, mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    unfold cutR
    split_ifs with h
    · constructor
      · rintro ⟨p, hp | hp, hpV⟩
        · exact Or.inl ⟨p, hp, hpV⟩
        · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hp
          exact Or.inr ⟨h, i, hd z h i ⟨w, hw, hpV⟩⟩
      · rintro (⟨p, hp, hpV⟩ | ⟨-, i, n, hn⟩)
        · exact ⟨p, Or.inl hp, hpV⟩
        · exact ⟨_, Or.inr (mem_iUnion.2 ⟨i, _, (d n).2, rfl⟩), hn⟩
    · exact ⟨Or.inl, fun k => k.resolve_right fun k' => h k'.1⟩
  rw [e]
  exact (MeasurableSet.const _).union (mR.inter (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun n =>
    ((mg i).comp (measurable_id.prodMk measurable_const)) hV.measurableSet))

/-- "The point `p z` lies in the component at `u`" is a Borel condition. -/
theorem meas_region {K : Z → Set Sph} (hK : ∀ z, IsClosed (K z)) (mK : ∀ V : Set Sph, IsOpen V → MeasurableSet {z | (K z ∩ V).Nonempty}) (u : ℂ)
    {p : Z → Sph} (mp : Measurable p) : MeasurableSet {z | p z ∈ region (K z) u} := by
  have mc : Measurable fun z => code (K z) := by
    refine measurable_pi_iff.2 fun n => measurable_to_bool ?_
    have e : (fun z => code (K z) n) ⁻¹' {true} = {z | (K z ∩ B n).Nonempty} := by ext z; simp [code]
    rw [e]; exact mK _ (B_open n)
  have e : {z | p z ∈ region (K z) u} = ⋃ n, {z | Reached u (code (K z)) n} ∩ {z | p z ∈ B n} := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    rw [region_eq (hK z) u, mem_Ur]
  rw [e]
  exact MeasurableSet.iUnion fun n => (mc (measurable_reached u n)).inter (mp (B_open n).measurableSet)

end

/-! ### The core -/

/-- **`CoreStep`.** -/
theorem coreStep : CoreStep := by
  classical
  intro Z _ _ g R mg mR hR
  let K := cutR g R
  have hK := closed_cutR hR
  have mK := fun V hV => meas_cutR mg mR hR (V := V) hV
  let u : ℕ → ℂ := denseSeq ℂ
  have mt : ∀ w : ℂ, Measurable fun z => g z 0 w := fun w => (mg 0).comp (measurable_id.prodMk measurable_const)
  choose Φ mΦ hΦ using fun n => exists_borel_inner K hK mK (u n) (fun _ => pt 0) (fun z => tail (g z)) measurable_const (mt 0)
  let In : ℕ → Set Z := fun n => {z | g z 0 ⟨-2, 1/2⟩ ∈ region (K z) (u n)}
  have mIn : ∀ n, MeasurableSet (In n) := fun n => meas_region hK mK (u n) (mt _)
  let N : Z → ℕ := fun z => if h : ∃ n, z ∈ In n then Nat.find h else 0
  have mN : Measurable N := by
    refine measurable_to_countable' fun n => ?_
    have e : N ⁻¹' {n} = ((In n ∩ ⋂ m, ⋂ (_ : m < n), (In m)ᶜ) ∪ ({_z : Z | n = 0} ∩ ⋂ m, (In m)ᶜ)) := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq]
      by_cases h : ∃ n, z ∈ In n
      · rw [show N z = Nat.find h from dite_eq_left h, Nat.find_eq_iff]
        exact ⟨Or.inl, fun k => k.resolve_right fun k' => h.elim fun m hm => k'.2 m hm⟩
      · rw [show N z = 0 from dite_eq_right h]
        exact ⟨fun k => Or.inr ⟨k.symm, fun m hm => h ⟨m, hm⟩⟩, fun k => (k.resolve_left fun k' => h ⟨n, k'.1⟩).1.symm⟩
    rw [e]
    exact ((mIn n).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (mIn m).compl)).union
      ((MeasurableSet.const _).inter (MeasurableSet.iInter fun m => (mIn m).compl))
  have mΨ : Measurable fun z => bk (Φ (N z) z) := by
    have h : Measurable fun x : ℕ × Z => bk (Φ x.1 x.2) := measurable_from_prod_countable_right fun n =>
      measurable_bk.comp (Measurable.of_eval fun x => (mΦ n).comp (measurable_id.prodMk measurable_const))
    exact h.comp (mN.prodMk measurable_id)
  refine ⟨fun z => fillChart (bk (Φ (N z) z)), R ∩ {z | bk (Φ (N z) z) ∈ GoodB},
    N7_3Fin.measurable_fillChart.comp ((mΨ.comp measurable_fst).prodMk measurable_snd), mR.inter (mΨ meas_good), inter_subset_left,
    fun z hz => core_of_good hz.2, fun z hz C => ?_⟩
  have eK : K z = cut (g z) := ite_eq_left hz
  have hb := base_mem C
  have hO : IsOpen (commOf (g z)) := by
    show IsOpen (connectedComponentIn (half \ ⋃ i, g z i '' transverse) _)
    rw [← cut_compl]; exact (closed_cut C.cont).isOpen_compl.connectedComponentIn
  -- an inner point of the sequence
  have hreg : ∀ {v : ℂ}, pt v ∈ commOf (g z) → region (K z) v = commOf (g z) := fun {v} hv => by
    show connectedComponentIn (K z)ᶜ (pt v) = _
    rw [eK, cut_compl]; exact (connectedComponentIn_eq hv).symm
  have hex : ∃ n, z ∈ In n := by
    obtain ⟨_, hv⟩ := id hb |> fun h => (⟨_, h⟩ : (commOf (g z)).Nonempty)
    obtain ⟨v, -, rfl⟩ := comm_sub hv
    obtain ⟨n, hn⟩ := (denseRange_denseSeq ℂ).exists_mem_open (hO.preimage OnePoint.continuous_coe) ⟨v, hv⟩
    exact ⟨n, by show _ ∈ region (K z) (u n); rw [hreg hn]; exact hb⟩
  have hN : z ∈ In (N z) := by rw [show N z = Nat.find hex from dite_eq_left hex]; exact Nat.find_spec hex
  have hu : pt (u (N z)) ∈ commOf (g z) := by
    have h1 : g z 0 ⟨-2, 1/2⟩ ∈ connectedComponentIn (K z)ᶜ (pt (u (N z))) := hN
    have h2 : pt (u (N z)) ∈ (K z)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨_, h1⟩
    have h3 := mem_connectedComponentIn h2
    rw [connectedComponentIn_eq h1, eK, cut_compl] at h3; exact h3
  have hn : NormalI (commOf (g z)) (u (N z)) (pt 0) (tail (g z)) (Φ (N z) z) := by
    have h := hΦ (N z) z
    rw [hreg hu] at h
    exact h (exists_normal C hu) fun f f' => normal_unique C
  have hE : EqOn (fillChart (bk (Φ (N z) z))) (Φ (N z) z) (closure half) := fill_bk hn.1.2
  have hn' := normalI_congr hE zero_mem_closure_half pole_mem_closure_half hn
  obtain ⟨y, -, ey⟩ := tail_eq C
  have hi : ∀ {f : SphereMap}, NormalI (commOf (g z)) (u (N z)) (pt 0) (tail (g z)) f → InjOn f (closure half) := fun h =>
    chart_inj C ⟨h.1, h.2.1, h.2.2.1⟩ (ey ▸ pt_off y)
  have hm : MapsTo (Φ (N z) z) half half := fun v hv => comm_sub (hn.1.1.2.2.1.mapsTo hv)
  exact ⟨⟨hz, good_of_core ⟨hn.1.2, hi hn, hm, hm.closure_of_continuousOn hn.1.2⟩⟩, ⟨hn'.1, hn'.2.1, rfl⟩, hi hn'⟩

end IGBlueprint.Lib.N11_4Tfb
