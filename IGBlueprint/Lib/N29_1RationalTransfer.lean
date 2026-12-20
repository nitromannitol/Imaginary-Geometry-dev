import IGBlueprint.Lib.N29_1StationaryOrder
import IGBlueprint.Lib.N29_1SideEvent
import IGBlueprint.Laws

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- A countable test for the absence of any interval contained in a proper line. -/
theorem no_arc_iff_rational {f b : ℝ → ℂ} (hf : ProperLine f) (hb : Continuous b) :
    (∀ u v : ℝ, u < v → ¬ b '' Icc u v ⊆ range f) ↔
    ∀ q r : ℚ, q < r → ∃ a : ℚ, q < a ∧ a < r ∧ b a ∈ upSet f ∪ downSet f := by
  have hcov := hf.sides.2.2.2.1
  constructor
  · intro h q r hqr
    have hqr' : (q : ℝ) < (r : ℝ) := by exact_mod_cast hqr
    let u := (q : ℝ) + ((r : ℝ)-(q : ℝ))/3
    let v := (q : ℝ) + 2*((r : ℝ)-(q : ℝ))/3
    obtain ⟨z,⟨t,ht,rfl⟩,hz⟩ := not_subset.1 (h u v (by dsimp [u,v]; linarith))
    have hU : IsOpen (upSet f ∪ downSet f) := hf.sides.1.union hf.sides.2.1
    have ht' : t ∈ b ⁻¹' (upSet f ∪ downSet f) ∩ Ioo (q : ℝ) (r : ℝ) := by
      refine ⟨hcov ▸ hz,?_⟩
      constructor <;> dsimp [u,v] at ht <;> linarith [ht.1,ht.2]
    obtain ⟨a,ha,hqa,har⟩ := Rat.denseRange_cast.exists_mem_open ((hU.preimage hb).inter isOpen_Ioo) ⟨t,ht'⟩
    exact ⟨a,by exact_mod_cast hqa,by exact_mod_cast har,ha⟩
  · intro h u v huv hsub
    obtain ⟨q,huq,hqv⟩ := exists_rat_btwn huv
    obtain ⟨r,hqr,hrv⟩ := exists_rat_btwn hqv
    obtain ⟨a,hqa,har,ha⟩ := h q r (by exact_mod_cast hqr)
    have hqa' : (q : ℝ) < a := by exact_mod_cast hqa
    have har' : (a : ℝ) < r := by exact_mod_cast har
    rw [hcov] at ha
    exact ha (hsub (mem_image_of_mem _ ⟨(huq.trans hqa').le,(har'.trans hrv).le⟩))

/-- Measurable upper-side test on the proper-line set, using rational ball chains to high anchors.
-/
theorem exists_measurableSet_mem_upSet' {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℝ → ℂ}
    (hm : ∀ q : ℚ, Measurable (fun ω => f ω q)) {z : Ω → ℂ} (hz : Measurable z) :
    ∃ E : Set Ω, MeasurableSet E ∧ ∀ ω, ProperLine (f ω) → (ω ∈ E ↔ z ω ∈ upSet (f ω)) := by
  -- The upper component is characterized by its rational ball chains to the high anchors.
  choose E hE he using fun n : ℕ => exists_measurableSet_connectedComponent_compl hm hz
    (measurable_const (a := (n : ℂ)*Complex.I))
  let B := ⋃ m : ℕ, ⋂ n ≥ m, E n
  refine ⟨B,MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => hE n,?_⟩
  intro ω hf
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  constructor
  · intro h
    have h' : ∀ᶠ n : ℕ in atTop, z ω ∈ connectedComponentIn (range (f ω))ᶜ ((n : ℂ)*Complex.I) := by
      obtain ⟨m,hm⟩ := mem_iUnion.1 h
      exact eventually_atTop.2 ⟨m,fun n hn => (he n ω hf).1 (mem_iInter.1 (mem_iInter.1 hm n) hn)⟩
    obtain ⟨hUp,hDn,hdisj,hcov,hc,-,⟨Y,hY⟩,-⟩ := hf.sides
    obtain ⟨n,hn,hYn⟩ := (h'.and (hnat.eventually (eventually_ge_atTop Y))).exists
    have hanchor : (n : ℂ)*Complex.I ∈ upSet (f ω) := by simpa using hY n hYn
    rwa [cc_eq_of_split hUp hDn hdisj hcov hc hanchor] at hn
  · intro h
    have h' := hnat.eventually h
    have hn : ∀ᶠ n : ℕ in atTop, ω ∈ E n := by
      filter_upwards [h'] with n hn
      exact (he n ω hf).2 (by simpa using hn)
    obtain ⟨m,hm⟩ := eventually_atTop.1 hn
    exact mem_iUnion.2 ⟨m,mem_iInter.2 fun n => mem_iInter.2 fun hn => hm n hn⟩

/-- The no-run-along and no reverse ordered-visit assertions transfer from translated
actual path pairs to a measurable canonical observation with the specified law. -/
theorem ae_stationary_inputs_of_observations {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {μ : Measure Ξ} {Y : Ω → Ξ} (hY : HasLawOn P Y μ)
    {f b : Ξ → ℝ → ℂ} {F B : Ω → ℝ → ℂ}
    (hfm : ∀ q : ℚ, Measurable fun y => f y q) (hbm : ∀ q : ℚ, Measurable fun y => b y q)
    (hf : ∀ᵐ y ∂μ, ProperLine (f y)) (hb : ∀ᵐ y ∂μ, Continuous (b y))
    (hF : ∀ᵐ x ∂P, ProperLine (F x)) (hB : ∀ᵐ x ∂P, Continuous (B x))
    (htrans : ∀ᵐ x ∂P, ∃ w : ℂ, (∀ t, F x t = f (Y x) t + w) ∧ (∀ t, B x t = b (Y x) t + w))
    (harc : ∀ᵐ x ∂P, ∀ u v, u < v → ¬ B x '' Icc u v ⊆ range (F x))
    (hdir : (∀ᵐ x ∂P, ∀ t, B x t ∈ range (F x) → ¬ Switches (B x) (downSet (F x)) (upSet (F x)) t) ∨
      (∀ᵐ x ∂P, ∀ t, B x t ∈ range (F x) → ¬ Switches (B x) (upSet (F x)) (downSet (F x)) t)) :
    (∀ᵐ y ∂μ, ∀ u v, u < v → ¬ b y '' Icc u v ⊆ range (f y)) ∧
    ((∀ᵐ y ∂μ, ∀ t, b y t ∈ range (f y) → ¬ Switches (b y) (downSet (f y)) (upSet (f y)) t) ∨
      (∀ᵐ y ∂μ, ∀ t, b y t ∈ range (f y) → ¬ Switches (b y) (upSet (f y)) (downSet (f y)) t)) := by
  choose U hU heU using fun q : ℚ => exists_measurableSet_mem_upSet' hfm (hbm q)
  choose D hD heD using fun q : ℚ => exists_measurableSet_mem_downSet hfm (hbm q)
  let A : Set Ξ := ⋂ q : ℚ, ⋂ r : {r : ℚ // q < r}, ⋃ a : {a : ℚ // q < a ∧ a < r.1}, U a ∪ D a
  have hA : MeasurableSet A := MeasurableSet.iInter fun q => MeasurableSet.iInter fun r =>
    MeasurableSet.iUnion fun a => (hU a).union (hD a)
  have hAtest (y : Ξ) (hfy : ProperLine (f y)) : y ∈ A ↔
      ∀ q r : ℚ, q < r → ∃ a : ℚ, q < a ∧ a < r ∧ b y a ∈ upSet (f y) ∪ downSet (f y) := by
    simp only [A,mem_iInter,mem_iUnion,mem_union,heU _ _ hfy,heD _ _ hfy,Subtype.exists,Subtype.forall,and_assoc]
    constructor
    · intro h q r hr
      obtain ⟨a,ha,h⟩ := h q r hr
      exact ⟨a,ha.1,ha.2,h⟩
    · intro h q r hr
      obtain ⟨a,ha,hb,h⟩ := h q r hr
      exact ⟨a,⟨ha,hb⟩,h⟩
  have hfY : ∀ᵐ x ∂P, ProperLine (f (Y x)) := ae_of_ae_map hY.1 (p := fun y => ProperLine (f y)) (by rwa [hY.2])
  have hAY : ∀ᵐ x ∂P, Y x ∈ A := by
    filter_upwards [hF,hB,htrans,harc,hfY] with x hfx hbx ⟨w,hf',hb'⟩ hx hfy
    have hfr : range (F x) = (fun z => z+w) '' range (f (Y x)) := by
      rw [← range_comp]; exact congrArg range (funext hf')
    apply (hAtest _ hfy).2
    intro q r hqr
    obtain ⟨a,hqa,har,ha⟩ := (no_arc_iff_rational hfx hbx).1 hx q r hqr
    rw [hb'] at ha
    exact ⟨a,hqa,har,ha.imp (sides_translate hfy hfx hfr _).1.1 (sides_translate hfy hfx hfr _).2.1⟩
  have hAae : ∀ᵐ y ∂μ, y ∈ A := by
    rw [← hY.2]
    exact (ae_map_iff hY.1 hA).2 hAY
  have harc' : ∀ᵐ y ∂μ, ∀ u v, u < v → ¬ b y '' Icc u v ⊆ range (f y) := by
    filter_upwards [hf,hb,hAae] with y hfy hby hy
    exact (no_arc_iff_rational hfy hby).2 ((hAtest y hfy).1 hy)
  refine ⟨harc',?_⟩
  -- Both reverse and forward directed switches are checked by rational visits.
  let E (S T : ℚ → Set Ξ) := ⋃ q : ℚ, ⋃ r : {r : ℚ // q < r}, S q ∩ T r
  have hE (S T : ℚ → Set Ξ) (hS : ∀ q, MeasurableSet (S q)) (hT : ∀ q, MeasurableSet (T q)) :
      MeasurableSet (E S T) := MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun r => (hS q).inter (hT r)
  have htransfer (S T : ℚ → Set Ξ) (hS : ∀ q, MeasurableSet (S q)) (hT : ∀ q, MeasurableSet (T q))
      (h : ∀ᵐ x ∂P, Y x ∉ E S T) : ∀ᵐ y ∂μ, y ∉ E S T := by
    rw [← hY.2]
    exact (ae_map_iff hY.1 (hE S T hS hT).compl).2 h
  rcases hdir with hrev | hfor
  · left
    have hno : ∀ᵐ y ∂μ, y ∉ E D U := htransfer D U hD hU (by
      filter_upwards [hrev,hF,hB,htrans,harc,hfY] with x hrev' hfx hbx ⟨w,hf',hb'⟩ hx hfy
      have hfr : range (F x) = (fun z => z+w) '' range (f (Y x)) := by rw [← range_comp]; exact congrArg range (funext hf')
      intro he
      obtain ⟨q,hq⟩ := mem_iUnion.1 he
      obtain ⟨r,hr⟩ := mem_iUnion.1 hq
      obtain ⟨s,-,hs,hS⟩ := exists_switch hfx hbx hx (Or.inr ⟨rfl,rfl⟩)
        (show (q : ℝ) < r.1 by exact_mod_cast r.2)
        (by rw [hb']; exact (sides_translate hfy hfx hfr _).2.2 ((heD q _ hfy).1 hr.1))
        (by rw [hb']; exact (sides_translate hfy hfx hfr _).1.2 ((heU r.1 _ hfy).1 hr.2))
      exact hrev' s hs hS)
    filter_upwards [hf,hb,harc',hno] with y hfy hby hy hn t ht hsw
    obtain ⟨q,r,hqr,hq,hr⟩ := (exists_switch_iff_rational hfy hby hy (Or.inr ⟨rfl,rfl⟩)).1 ⟨t,hsw⟩
    exact hn (mem_iUnion.2 ⟨q,mem_iUnion.2 ⟨⟨r,hqr⟩,(heD q y hfy).2 hq,(heU r y hfy).2 hr⟩⟩)
  · right
    have hno : ∀ᵐ y ∂μ, y ∉ E U D := htransfer U D hU hD (by
      filter_upwards [hfor,hF,hB,htrans,harc,hfY] with x hfor' hfx hbx ⟨w,hf',hb'⟩ hx hfy
      have hfr : range (F x) = (fun z => z+w) '' range (f (Y x)) := by rw [← range_comp]; exact congrArg range (funext hf')
      intro he
      obtain ⟨q,hq⟩ := mem_iUnion.1 he
      obtain ⟨r,hr⟩ := mem_iUnion.1 hq
      obtain ⟨s,-,hs,hS⟩ := exists_switch hfx hbx hx (Or.inl ⟨rfl,rfl⟩)
        (show (q : ℝ) < r.1 by exact_mod_cast r.2)
        (by rw [hb']; exact (sides_translate hfy hfx hfr _).1.2 ((heU q _ hfy).1 hr.1))
        (by rw [hb']; exact (sides_translate hfy hfx hfr _).2.2 ((heD r.1 _ hfy).1 hr.2))
      exact hfor' s hs hS)
    filter_upwards [hf,hb,harc',hno] with y hfy hby hy hn t ht hsw
    obtain ⟨q,r,hqr,hq,hr⟩ := (exists_switch_iff_rational hfy hby hy (Or.inl ⟨rfl,rfl⟩)).1 ⟨t,hsw⟩
    exact hn (mem_iUnion.2 ⟨q,mem_iUnion.2 ⟨⟨r,hqr⟩,(heU q y hfy).2 hq,(heD r y hfy).2 hr⟩⟩)

end IGBlueprint.Lib.N29_1
