import IGBlueprint.Lib.N4_7
import InteractingSLE.Spec.Sobolev.CondMean
import LQGMetric.Field.RandomDistVersion

/-!
# Node 4.7, third conjunct: a measurable inverse of the slit record

IG.tex 1576-1580. For `0 < s < 1` and a window `U` the field `h` of `U` is recovered from the
patch `⟨win (points U \ K), restrictField _ h⟩` by a measurable map, whenever `points U \ K` is
open, `dimH K < 2 - 2s` and `h` is locally `H^{-s}`.

The map is `pairJInv U ∘ (c ↦ coord s (comb U c))` (Leo's measurable inverse of the countable
pairing map). The coordinate `coord s φ p` is a `limsup` of readings `p.read (fam i)` of a fixed
countable family `fam` of `PlaneTest`s, where at level `n` the first index is taken which is
`H^s`-close to `φ` (through an intermediate test of `U`) and supported in the observed domain.
For a slit record, the readings converge to `h φ` by the local `H^{-s}` bound, and admissible
indices exist by the small cutoffs near the thin set (`exists_small_cutoff`) and density of the
family (`exists_gen`, Leo's dense sequences `denseSeqK` on finite unions of basic open sets).
-/

noncomputable section

open MeasureTheory Set Filter Topology Function Metric
open scoped ENNReal NNReal ContDiff Real Distributions Classical

namespace IGBlueprint.Lib.N4_7Inv

open IGBlueprint IGBlueprint.Lib.N4_7 InteractingSLE.Sobolev LQGMetric TopologicalSpace

/-! ### Measurability on patches -/

theorem measurableSet_open_sub {O : Set ℂ} (hO : IsOpen O) :
    MeasurableSet {V : Window | O ⊆ points V} := by
  have e : {V : Window | O ⊆ points V} = {V : Window | (O \ points V).Nonempty}ᶜ := by
    ext V
    simp only [mem_setOf_eq, mem_compl_iff, not_nonempty_iff_eq_empty, diff_eq_empty]
  rw [e]
  have hg : {V : Window | (O \ points V).Nonempty} ∈ {B : Set Window | ∃ U : Set ℂ, IsOpen U ∧
      B = {V : Window | (U \ points V).Nonempty}} := ⟨O, hO, rfl⟩
  exact (MeasurableSpace.measurableSet_generateFrom hg).compl

theorem measurableSet_compact_sub {C : Set ℂ} (hC : IsCompact C) :
    MeasurableSet {V : Window | C ⊆ points V} := by
  have e : {V : Window | C ⊆ points V} =
      ⋃ n : ℕ, {V : Window | thickening (1 / ((n : ℝ) + 1)) C ⊆ points V} := by
    ext V
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro h
      obtain ⟨δ, hδ, hsub⟩ := hC.exists_thickening_subset_open
        (show IsOpen (points V) from V.isOpen) h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      exact ⟨n, (thickening_mono hn.le C).trans hsub⟩
    · rintro ⟨n, hn⟩
      exact (self_subset_thickening (by positivity) C).trans hn
  rw [e]
  exact MeasurableSet.iUnion fun n => measurableSet_open_sub isOpen_thickening

theorem measurable_obs : Measurable fun p : Patch => (p.dom, p.read) := comap_measurable _

theorem measurable_read (ψ : PlaneTest) : Measurable fun p : Patch => p.read ψ :=
  (measurable_pi_apply ψ).comp (measurable_snd.comp measurable_obs)

theorem measurable_dom : Measurable fun p : Patch => p.dom :=
  measurable_fst.comp measurable_obs

/-! ### Measurable selection of the first admissible index -/

theorem sel_ex {α : Type*} (A : ℕ → α → Prop) (x : α) : ∃ i, A i x ∨ ¬ ∃ j, A j x := by
  by_cases h : ∃ j, A j x
  · obtain ⟨j, hj⟩ := h
    exact ⟨j, Or.inl hj⟩
  · exact ⟨0, Or.inr h⟩

/-- the value at the first admissible index, `0` if there is none -/
def sel {α : Type*} (A : ℕ → α → Prop) (f : ℕ → α → ℝ) (x : α) : ℝ :=
  (fun i y => if A i y then f i y else 0) (Nat.find (sel_ex A x)) x

theorem sel_spec {α : Type*} {A : ℕ → α → Prop} {f : ℕ → α → ℝ} {x : α} (h : ∃ j, A j x) :
    ∃ i, A i x ∧ sel A f x = f i x := by
  rcases Nat.find_spec (sel_ex A x) with hA | hn
  · exact ⟨_, hA, by simp only [sel]; exact if_pos hA⟩
  · exact absurd h hn

theorem measurable_sel {α : Type*} [MeasurableSpace α] (A : ℕ → α → Prop)
    (hA : ∀ i, MeasurableSet {x | A i x}) (f : ℕ → α → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (sel A f) := by
  have hE : MeasurableSet {x | ∃ j, A j x} := by
    rw [setOf_exists]
    exact MeasurableSet.iUnion hA
  exact Measurable.find (f := fun i y => if A i y then f i y else 0)
    (p := fun i x => A i x ∨ ¬ ∃ j, A j x)
    (fun i => Measurable.ite (hA i) (hf i) measurable_const)
    (fun i => (hA i).union hE.compl) (sel_ex A)

/-! ### A countable family of tests on `⊤`, dense with support control -/

theorem exists_enum : ∃ e : ℕ → Set ℂ, (∀ i, IsOpen (e i)) ∧
    ∀ z W, IsOpen W → z ∈ W → ∃ i, z ∈ e i ∧ e i ⊆ W := by
  have hb := isBasis_countableBasis ℂ
  obtain ⟨v₀, hv₀, -, -⟩ := hb.exists_subset_of_mem_open (mem_univ (0 : ℂ)) isOpen_univ
  obtain ⟨e, he⟩ := (countable_countableBasis ℂ).exists_eq_range ⟨v₀, hv₀⟩
  refine ⟨e, fun i => hb.isOpen (by rw [he]; exact mem_range_self i), fun z W hW hz => ?_⟩
  obtain ⟨v, hv, hzv, hvW⟩ := hb.exists_subset_of_mem_open hz hW
  rw [he] at hv
  obtain ⟨i, rfl⟩ := hv
  exact ⟨i, hzv, hvW⟩

/-- an enumeration of a countable basis of `ℂ` -/
def enum : ℕ → Set ℂ := exists_enum.choose

theorem enum_open (i : ℕ) : IsOpen (enum i) := exists_enum.choose_spec.1 i

theorem enum_basis {z : ℂ} {W : Set ℂ} (hW : IsOpen W) (hz : z ∈ W) :
    ∃ i, z ∈ enum i ∧ enum i ⊆ W :=
  exists_enum.choose_spec.2 z W hW hz

/-- finite unions of basic open sets -/
def bW (t : Finset ℕ) : Window := ⟨⋃ i ∈ t, enum i, isOpen_biUnion fun i _ => enum_open i⟩

theorem mem_bW {t : Finset ℕ} {z : ℂ} : z ∈ points (bW t) ↔ ∃ i ∈ t, z ∈ enum i := by
  show z ∈ ⋃ i ∈ t, enum i ↔ _
  simp only [mem_iUnion, exists_prop]

theorem exists_cover {C W : Set ℂ} (hC : IsCompact C) (hW : IsOpen W) (hCW : C ⊆ W) :
    ∃ t : Finset ℕ, C ⊆ points (bW t) ∧ points (bW t) ⊆ W := by
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun i : {i : ℕ // enum i ⊆ W} => enum i.1)
    (fun i => enum_open i.1) (fun z hz => by
      obtain ⟨i, hzi, hiW⟩ := enum_basis hW (hCW hz)
      exact mem_iUnion.2 ⟨⟨i, hiW⟩, hzi⟩)
  refine ⟨t.map (Embedding.subtype _), fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (ht hz)
    exact mem_bW.2 ⟨i.1, Finset.mem_map_of_mem _ hi, hzi⟩
  · obtain ⟨i, hi, hzi⟩ := mem_bW.1 hz
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    exact j.2 hzi

/-- the test on `⊤` given by a dense-sequence element on a finite union of basic sets -/
def gen (q : Finset ℕ × (ℕ × ℕ)) : PlaneTest := asTest ⊤ (distGen (bW q.1) q.2)

theorem gen_apply (q : Finset ℕ × (ℕ × ℕ)) (z : ℂ) : gen q z = distGen (bW q.1) q.2 z :=
  asTest_apply le_top _ z

theorem tsupport_gen (q : Finset ℕ × (ℕ × ℕ)) : tsupport (gen q) ⊆ points (bW q.1) := by
  have e : (gen q : ℂ → ℝ) = distGen (bW q.1) q.2 := funext (gen_apply q)
  rw [e]
  exact (distGen (bW q.1) q.2).tsupport_subset

/-- an enumeration of the family `gen` -/
def fam : ℕ → PlaneTest := fun i => gen ((exists_surjective_nat (Finset ℕ × (ℕ × ℕ))).choose i)

theorem exists_fam (q : Finset ℕ × (ℕ × ℕ)) : ∃ i, fam i = gen q := by
  obtain ⟨i, hi⟩ := (exists_surjective_nat (Finset ℕ × (ℕ × ℕ))).choose_spec q
  exact ⟨i, by simp only [fam, hi]⟩

theorem exists_small {X ε : ℝ≥0∞} (hX : X ≠ ⊤) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ X * ENNReal.ofReal r < ε := by
  obtain ⟨r, -, h0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.div_pos hε.ne' hX)
  exact ⟨r, ENNReal.ofReal_pos.1 h0, ENNReal.mul_lt_of_lt_div' hr⟩

/-- **Density with support control**: a smooth compactly supported `g` supported in an open `W`
is approximated in `H^s` by members of `fam` supported in `W`. -/
theorem exists_gen {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) {W : Set ℂ} (hW : IsOpen W) (hgW : tsupport g ⊆ W)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ i, tsupport (fam i) ⊆ W ∧ sobolevSq s (fun z => g z - fam i z) < ε := by
  obtain ⟨t, hgt, htW⟩ := exists_cover hgc.isCompact hW hgW
  obtain ⟨n, hn⟩ := exists_exhaustK_superset (bW t) hgc.isCompact hgt
  let G : 𝓓^{⊤}_{exhaustK (bW t) n}(ℂ, ℝ) :=
    ⟨g, hg, fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hn h)⟩
  obtain ⟨R, hR⟩ := (exhaustK (bW t) n).isCompact.isBounded.subset_ball (0 : ℂ)
  set M := volume (ball (0 : ℂ) R) + (ENNReal.ofReal (gagConst s))⁻¹ *
    (8 * volume (ball (0 : ℂ) R) * gagJ s 1) with hMdef
  have hM : M ≠ ⊤ := by
    have hc : ENNReal.ofReal (gagConst s) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact gagConst_pos s
    exact (ENNReal.add_lt_top.2 ⟨measure_ball_lt_top, ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hc)) (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (by simp) measure_ball_lt_top) (gagJ_lt_top hs0 hs1 1))⟩).ne
  obtain ⟨r, hr, hrM⟩ := exists_small hM hε
  let N : 𝓓^{⊤}_{exhaustK (bW t) n}(ℂ, ℝ) → ℝ := fun f =>
    ContDiffMapSupportedIn.seminorm ℝ ℂ ℝ ⊤ (exhaustK (bW t) n) 0 (G - f) +
      ContDiffMapSupportedIn.seminorm ℝ ℂ ℝ ⊤ (exhaustK (bW t) n) 1 (G - f)
  have hNc : Continuous N := by
    have hw := ContDiffMapSupportedIn.withSeminorms ℝ ℂ ℝ ⊤ (exhaustK (bW t) n)
    exact ((hw.continuous_seminorm 0).comp (continuous_const.sub continuous_id)).add
      ((hw.continuous_seminorm 1).comp (continuous_const.sub continuous_id))
  obtain ⟨k, hk⟩ := (denseRange_denseSeqK (bW t) n).exists_mem_open
    (isOpen_lt hNc continuous_const) ⟨G, by
      show N G < Real.sqrt r
      simp only [N, sub_self, map_zero, add_zero]
      exact Real.sqrt_pos.2 hr⟩
  obtain ⟨i, hi⟩ := exists_fam (t, (n, k))
  refine ⟨i, ?_, ?_⟩
  · rw [hi]; exact (tsupport_gen _).trans htW
  · set d := denseSeqK (bW t) n k
    have e : (fun z => g z - fam i z) = ⇑(G - d) := by
      funext z
      rw [hi, gen_apply]
      rfl
    have hN0 : 0 ≤ N d := by positivity
    have hk' : N d ^ 2 < r := (Real.lt_sqrt hN0).1 hk
    rw [e]
    calc sobolevSq s ⇑(G - d) ≤ ENNReal.ofReal (N d ^ 2) * M := sobolevSq_le_seminorm hR hs0 hs1.le _
      _ ≤ ENNReal.ofReal r * M := by gcongr
      _ = M * ENNReal.ofReal r := mul_comm _ _
      _ < ε := hrM

/-! ### The coordinates -/

/-- a radius whose closed neighbourhood of the support stays in the window -/
def rad (U : Window) (φ : Test U) : ℝ :=
  (φ.hasCompactSupport.isCompact.exists_cthickening_subset_open
    (show IsOpen (points U) from U.isOpen) φ.tsupport_subset).choose

theorem rad_pos (U : Window) (φ : Test U) : 0 < rad U φ :=
  (φ.hasCompactSupport.isCompact.exists_cthickening_subset_open
    (show IsOpen (points U) from U.isOpen) φ.tsupport_subset).choose_spec.1

theorem cthickening_rad (U : Window) (φ : Test U) :
    cthickening (rad U φ) (tsupport φ) ⊆ points U :=
  (φ.hasCompactSupport.isCompact.exists_cthickening_subset_open
    (show IsOpen (points U) from U.isOpen) φ.tsupport_subset).choose_spec.2

/-- index `i` is good for `φ` at level `n` -/
def good (s : ℝ) {U : Window} (φ : Test U) (n i : ℕ) : Prop :=
  tsupport (fam i) ⊆ thickening (rad U φ) (tsupport φ) ∧
  ∃ g : Test U, tsupport g ⊆ thickening (rad U φ) (tsupport φ) ∧
    sobolevSq s ⇑(φ - g) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∧
    sobolevSq s (fun z => g z - fam i z) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1))

/-- index `i` is admissible for the patch `p` -/
def adm (s : ℝ) {U : Window} (φ : Test U) (n i : ℕ) (p : Patch) : Prop :=
  good s φ n i ∧ tsupport (fam i) ⊆ points p.dom

/-- the reconstructed pairing with `φ` -/
def coord (s : ℝ) {U : Window} (φ : Test U) (p : Patch) : ℝ :=
  limsup (fun n => sel (adm s φ n) (fun i q => q.read (fam i)) p) atTop

theorem measurableSet_adm (s : ℝ) {U : Window} (φ : Test U) (n i : ℕ) :
    MeasurableSet {p : Patch | adm s φ n i p} :=
  (MeasurableSet.const (good s φ n i)).inter
    (measurable_dom (measurableSet_compact_sub (fam i).hasCompactSupport.isCompact))

theorem measurable_coord (s : ℝ) {U : Window} (φ : Test U) : Measurable (coord s φ) := by
  unfold coord
  exact Measurable.limsup fun n =>
    measurable_sel _ (fun i => measurableSet_adm s φ n i) _ (fun i => measurable_read (fam i))

/-! ### Coordinates of a slit record -/

theorem asTest_apply_of {V : Window} (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ points V) (z : ℂ) : asTest V ψ z = ψ z := by
  have hex : ∃ χ : Test V, ∀ z, χ z = ψ z := ⟨⟨ψ, hψ, hc, hs⟩, fun z => rfl⟩
  exact Classical.epsilon_spec hex z

theorem tsupport_sub_subset {f g : ℂ → ℝ} {S : Set ℂ} (hS : IsClosed S) (hf : tsupport f ⊆ S)
    (hg : tsupport g ⊆ S) : tsupport (fun z => f z - g z) ⊆ S :=
  closure_minimal (fun z hz => by
    by_contra hzS
    apply hz
    show f z - g z = 0
    rw [image_eq_zero_of_notMem_tsupport fun h => hzS (hf h),
      image_eq_zero_of_notMem_tsupport fun h => hzS (hg h), sub_zero]) hS

theorem sq_le_of_sob {U : Window} {s : ℝ} (hs : 0 ≤ s) {h : Fld U} {CK : ℝ} (hCK : 0 < CK)
    {K' : Set ℂ} (hbd : ∀ χ : Test U, tsupport χ ⊆ K' → (h χ) ^ 2 ≤ CK * sobIG s χ)
    {χ : Test U} (hχ : tsupport χ ⊆ K') {e : ℝ} (he : 0 ≤ e)
    (hsob : sobolevSq s χ ≤ ENNReal.ofReal e) :
    (h χ) ^ 2 ≤ CK * ((2 * π) ^ 2 * (4 * π ^ 2) ^ s * e) := by
  have h1 := sobIG_le χ.contDiff χ.hasCompactSupport hs
  have h2 : ENNReal.ofReal (sobIG s χ) ≤
      ENNReal.ofReal ((2 * π) ^ 2 * (4 * π ^ 2) ^ s * e) := by
    rw [ENNReal.ofReal_mul (p := (2 * π) ^ 2 * (4 * π ^ 2) ^ s) (by positivity)]
    exact h1.trans (by gcongr)
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  exact (hbd χ hχ).trans (by gcongr)

/-- **The coordinates of a slit record** are the pairings of the field. -/
theorem coord_slit {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {U : Window} {K : Set ℂ}
    (hKo : IsOpen (points U \ K)) (hdim : dimH K < ENNReal.ofReal (2 - 2 * s))
    {h : Fld U} (hN : NegSob s h) (φ : Test U) :
    coord s φ ⟨win (points U \ K), restrictField (win (points U \ K)) h⟩ = h φ := by
  set V := win (points U \ K) with hVdef
  have hV : points V = points U \ K := by
    show interior (points U \ K) = points U \ K
    exact hKo.interior_eq
  have hVU : V ≤ U := fun z hz => (interior_subset hz : z ∈ points U \ K).1
  have hδ := rad_pos U φ
  have hK'c : IsCompact (cthickening (rad U φ) (tsupport φ)) :=
    φ.hasCompactSupport.isCompact.cthickening
  obtain ⟨CK, hCK, hbd⟩ := hN _ (cthickening_rad U φ) hK'c
  -- readings of the record
  have hread : ∀ i, tsupport (fam i) ⊆ points V →
      ∃ ψ' : Test U, (∀ z, ψ' z = fam i z) ∧
        Patch.read ⟨V, restrictField V h⟩ (fam i) = h ψ' := by
    intro i hi
    refine ⟨asTest U (asTest V (fam i)), fun z => ?_, ?_⟩
    · rw [asTest_apply hVU]
      exact asTest_apply_of _ (fam i).contDiff (fam i).hasCompactSupport hi z
    · show (if tsupport (fam i : ℂ → ℝ) ⊆ points V then
          restrictField V h (asTest V (fam i)) else 0) = _
      rw [if_pos hi, restrictField_apply hVU]
  -- admissible readings are close to `h φ`
  have hbound : ∀ n i, adm s φ n i ⟨V, restrictField V h⟩ →
      (Patch.read ⟨V, restrictField V h⟩ (fam i) - h φ) ^ 2 ≤
        4 * (CK * ((2 * π) ^ 2 * (4 * π ^ 2) ^ s * (1 / ((n : ℝ) + 1)))) := by
    rintro n i ⟨⟨hiW, g, hgW, h1, h2⟩, hiV⟩
    obtain ⟨ψ', hψ', hr⟩ := hread i hiV
    rw [hr]
    have hsub : ∀ {f : ℂ → ℝ}, tsupport f ⊆ thickening (rad U φ) (tsupport φ) →
        tsupport f ⊆ cthickening (rad U φ) (tsupport φ) :=
      fun hf => hf.trans (thickening_subset_cthickening _ _)
    have hφK : tsupport φ ⊆ cthickening (rad U φ) (tsupport φ) := self_subset_cthickening _
    have hgK := hsub hgW
    have hψe : (ψ' : ℂ → ℝ) = fam i := funext hψ'
    have hψK : tsupport ψ' ⊆ cthickening (rad U φ) (tsupport φ) := by
      rw [hψe]; exact hsub hiW
    have hc : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    have ha := sq_le_of_sob hs0.le hCK hbd (χ := φ - g)
      (tsupport_sub_subset isClosed_cthickening hφK hgK) hc h1
    have hb := sq_le_of_sob hs0.le hCK hbd (χ := g - ψ')
      (tsupport_sub_subset isClosed_cthickening hgK hψK) hc (by
        have e : ⇑(g - ψ') = fun z => g z - fam i z := funext fun z => by
          rw [← hψ' z]; rfl
        rw [e]; exact h2)
    have e : h ψ' - h φ = -(h (φ - g) + h (g - ψ')) := by
      rw [map_sub, map_sub]; ring
    rw [e, neg_sq]
    nlinarith [sq_nonneg (h (φ - g) - h (g - ψ'))]
  -- admissible indices exist
  have hex : ∀ n : ℕ, ∃ i, adm s φ n i ⟨V, restrictField V h⟩ := by
    intro n
    have hE : closure K ∩ points U ⊆ K := by
      rintro x ⟨hxc, hxU⟩
      by_contra hxK
      obtain ⟨y, hyU, hyK⟩ := mem_closure_iff.1 hxc _ hKo ⟨hxU, hxK⟩
      exact hyU.2 hyK
    set E₀ := closure K ∩ tsupport φ with hE₀def
    have hE₀ : IsCompact E₀ := φ.hasCompactSupport.isCompact.inter_left isClosed_closure
    have hE₀K : E₀ ⊆ K := fun z hz => hE ⟨hz.1, φ.tsupport_subset hz.2⟩
    have hH : μH[2 - 2 * s] E₀ = 0 := by
      have h := hausdorffMeasure_of_dimH_lt (s := E₀) (d := (2 - 2 * s).toNNReal)
        (lt_of_le_of_lt (dimH_mono hE₀K) hdim)
      rwa [Real.coe_toNNReal _ (by linarith)] at h
    obtain ⟨C, hC, hcut⟩ := exists_small_cutoff hs0 hs1 hE₀ hH
    obtain ⟨ζ, -, hζ1⟩ := exists_cutoff_testOn φ.hasCompactSupport.isCompact φ.tsupport_subset
    obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    obtain ⟨L, hL⟩ := exists_lipschitz_of_contDiff φ.contDiff φ.hasCompactSupport
    have hM' : ∀ x, |φ x| ≤ M := fun x => by rw [← Real.norm_eq_abs]; exact hM x
    set B := ENNReal.ofReal (M ^ 2) + (ENNReal.ofReal (gagConst s))⁻¹ *
      (ENNReal.ofReal (2 * M ^ 2) + ENNReal.ofReal (2 * max 1 (4 * M ^ 2)) * gagJ s L)
    have hB : B ≠ ⊤ := by
      have hc : ENNReal.ofReal (gagConst s) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact gagConst_pos s
      exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top
        (ENNReal.inv_ne_top.2 hc) (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (gagJ_lt_top hs0 hs1 L).ne⟩)⟩
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      ENNReal.ofReal_pos.2 (by positivity)
    obtain ⟨r, hr, hrB⟩ := exists_small (ENNReal.mul_ne_top hB hC) hpos
    obtain ⟨v, hv, -, ⟨O, hO, hE₀O, hvO⟩, hvC⟩ := hcut r hr
    have hψ : ContDiff ℝ ∞ (fun x => φ x * v x) := φ.contDiff.mul hv
    set χ₁ := mulTest ζ hψ
    have hχ₁ : ∀ x, χ₁ x = φ x * v x := by
      intro x
      rw [mulTest_apply]
      by_cases hx : x ∈ tsupport φ
      · rw [hζ1 hx, Pi.one_apply, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx]; ring
    set g : Test U := φ - χ₁ with hgdef
    have hgφ : tsupport g ⊆ tsupport φ := closure_mono fun z hz => mem_support.2 fun h0 =>
      (mem_support.1 hz) (by show φ z - χ₁ z = 0; rw [hχ₁, h0]; ring)
    have hgV : tsupport g ⊆ points V := by
      intro z hz
      rw [hV]
      refine ⟨φ.tsupport_subset (hgφ hz), fun hzK => ?_⟩
      have hzO : z ∈ O := hE₀O ⟨subset_closure hzK, hgφ hz⟩
      have hzero : ⇑g =ᶠ[𝓝 z] 0 := by
        filter_upwards [hO.mem_nhds hzO] with y hy
        show φ y - χ₁ y = 0
        rw [hχ₁, hvO hy, Pi.one_apply]; ring
      exact (notMem_tsupport_iff_eventuallyEq.2 hzero) hz
    have hgW : tsupport g ⊆ thickening (rad U φ) (tsupport φ) :=
      hgφ.trans (self_subset_thickening hδ _)
    have hsob : sobolevSq s ⇑(φ - g) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      have e : ⇑(φ - g) = fun x => φ x * v x := funext fun x => by
        show φ x - (φ x - χ₁ x) = _
        rw [hχ₁]; ring
      rw [e]
      calc sobolevSq s (fun x => φ x * v x) ≤ B * (l2Sq v + gagSq s v) :=
            sobolevSq_mul_le φ.contDiff φ.hasCompactSupport hv hM' hL hs0 hs1.le
        _ ≤ B * (C * ENNReal.ofReal r) := by gcongr
        _ = B * C * ENNReal.ofReal r := by ring
        _ ≤ _ := hrB.le
    obtain ⟨i, hiW, hisob⟩ := exists_gen hs0 hs1 g.contDiff g.hasCompactSupport
      (W := points V ∩ thickening (rad U φ) (tsupport φ))
      ((show IsOpen (points V) from V.isOpen).inter isOpen_thickening)
      (subset_inter hgV hgW) hpos
    exact ⟨i, ⟨hiW.trans inter_subset_right, g, hgW, hsob, hisob.le⟩,
      hiW.trans inter_subset_left⟩
  -- convergence of the selected readings
  have htend : Tendsto (fun n => sel (adm s φ n) (fun i q => q.read (fam i))
      ⟨V, restrictField V h⟩) atTop (𝓝 (h φ)) := by
    set A := (2 * π) ^ 2 * (4 * π ^ 2) ^ s
    have hsq : Tendsto (fun n => (sel (adm s φ n) (fun i q => q.read (fam i))
        ⟨V, restrictField V h⟩ - h φ) ^ 2) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n : ℕ => 4 * (CK * (A * (1 / ((n : ℝ) + 1))))) atTop (𝓝 0) := by
        have := ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul A).const_mul CK).const_mul 4
        rwa [mul_zero, mul_zero, mul_zero] at this
      refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) hlim
      obtain ⟨i, hai, hsel⟩ := sel_spec (f := fun i q => q.read (fam i)) (hex n)
      rw [hsel]
      exact hbound n i hai
    have habs := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at habs
    refine tendsto_sub_nhds_zero_iff.1 (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
    refine habs.congr fun n => ?_
    simp only [Function.comp_apply, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
  unfold coord
  exact htend.limsup_eq

/-! ### The inverse -/

/-- the measurable inverse of the slit record -/
def recover (s : ℝ) (U : Window) (p : Patch) : Fld U :=
  pairJInv U (fun c => coord s (comb U c) p)

/-- **Node 4.7, third conjunct**, with `NegSob` (the body of `NegSobolev`) and the slit record
written out. -/
theorem conj3 : ∀ (s : ℝ) (U : Window), 0 < s → s < 1 →
    ∃ R : Patch → Fld U, Measurable R ∧
      ∀ K ⊆ points U, IsOpen (points U \ K) → dimH K < ENNReal.ofReal (2 - 2 * s) →
        ∀ h : Fld U, NegSob s h →
          R ⟨win (points U \ K), restrictField (win (points U \ K)) h⟩ = h := by
  intro s U hs0 hs1
  refine ⟨recover s U, (measurable_pairJInv U).comp
    (Measurable.of_eval fun c => measurable_coord s (comb U c)), ?_⟩
  intro K _ hKo hdim h hN
  have e : (fun c => coord s (comb U c)
      ⟨win (points U \ K), restrictField (win (points U \ K)) h⟩) = pairJ U h :=
    funext fun c => coord_slit hs0 hs1 hKo hdim hN (comb U c)
  show pairJInv U _ = h
  rw [e, pairJInv_pairJ]

end IGBlueprint.Lib.N4_7Inv
