import MoT.S04L5
import MoT.S05M4D
import MoT.S05M4E

/-!
# 13.K, part G: events of a surface read in the chart with left length one

* `chain_event`: a Borel set `A` of fields gives a Borel set of chains, which contains the chain of one field `h` exactly when `h ∈ A`, for every `h` all
  of whose dilations agree about `A`.
* `gauged`: a Borel map of fields which is the chart with left length one, for every field in which this chart exists.
* `Gd γ h`: left length one is attained at one place, and the left length follows dilations.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13K

open MoT.Anc MoT.S05M4

variable {γ : ℝ}

/-- The dilation of a field, as a map of the field and the logarithm of the factor. -/
theorem measurable_dil (γ : ℝ) : Measurable fun q : HField × ℝ => chg γ hWin (mulChart (Real.exp q.2 : ℝ)) q.1 :=
  S05M6.measurable_chg_family γ (F := fun t : ℝ => mulChart (Real.exp t : ℝ)) (fun t => conf_mul_half (Real.exp_pos t)) fun z _ =>
    (Complex.measurable_ofReal.comp Real.measurable_exp).mul_const z

/-- The fields whose dilations are almost all in `A`. -/
def core (γ : ℝ) (A : Set HField) : Set HField := {h | volume {t : ℝ | chg γ hWin (mulChart (Real.exp t : ℝ)) h ∉ A} = 0}

theorem measurableSet_core (γ : ℝ) {A : Set HField} (hA : MeasurableSet A) : MeasurableSet (core γ A) :=
  measurable_measure_prodMk_left (measurable_dil γ hA.compl) (measurableSet_singleton 0)

theorem core_dil (γ : ℝ) (A : Set HField) {s : ℝ} (hs : 0 < s) (h : HField) : chg γ hWin (mulChart s) h ∈ core γ A ↔ h ∈ core γ A := by
  have e : {t : ℝ | chg γ hWin (mulChart (Real.exp t : ℝ)) (chg γ hWin (mulChart s) h) ∉ A} =
      (fun t => t + Real.log s) ⁻¹' {t : ℝ | chg γ hWin (mulChart (Real.exp t : ℝ)) h ∉ A} := by
    ext t
    simp only [mem_ofPred_eq, mem_preimage]
    rw [chg_mul_mul γ (conf_mul_half hs) (conf_mul_half (Real.exp_pos t)), Real.exp_add, Real.exp_log hs, ← Complex.ofReal_mul, mul_comm s]
  show volume _ = 0 ↔ volume _ = 0
  rw [e, measure_preimage_add_right]

theorem core_iff {A : Set HField} {h : HField} (hh : ∀ t : ℝ, 0 < t → (chg γ hWin (mulChart t) h ∈ A ↔ h ∈ A)) : h ∈ core γ A ↔ h ∈ A := by
  show volume _ = 0 ↔ _
  by_cases ha : h ∈ A
  · have : {t : ℝ | chg γ hWin (mulChart (Real.exp t : ℝ)) h ∉ A} = ∅ := eq_empty_of_forall_notMem fun t ht => ht ((hh _ (Real.exp_pos t)).2 ha)
    rw [this]; simp [ha]
  · have : {t : ℝ | chg γ hWin (mulChart (Real.exp t : ℝ)) h ∉ A} = univ := eq_univ_of_forall fun t ht => ha ((hh _ (Real.exp_pos t)).1 ht)
    rw [this]; simp [ha]

/-- The same as a set of surfaces. -/
def coreBead (γ : ℝ) (A : Set HField) : Set (Bead γ) := {b | Quot.lift (fun p : Dec hWin 0 => p.1 ∈ core γ A) (by
  rintro p _ ⟨a, ha, rfl⟩
  exact propext (core_dil γ A ha p.1).symm) b}

theorem measurableSet_coreBead (γ : ℝ) {A : Set HField} (hA : MeasurableSet A) : MeasurableSet (coreBead γ A) :=
  (show MeasurableSet (Prod.fst ⁻¹' core γ A : Set (Dec hWin 0)) from measurable_fst (measurableSet_core γ hA))

/-- The chains with an entry in the set `B`. -/
def someEntry {X : Type} (B : Set X) : Set (Chain X) := {c | Quotient.lift (fun r : RawChain X => ∃ n p, r n = some p ∧ p.2 ∈ B) (by
  have key : ∀ r s : RawChain X, SameChain r s → (∃ n p, r n = some p ∧ p.2 ∈ B) → ∃ n p, s n = some p ∧ p.2 ∈ B := by
    rintro r s ⟨e, h1, -⟩ ⟨n, p, hp, hB⟩
    have hn : (r n).isSome := by simp [hp]
    refine ⟨e ⟨n, hn⟩, (s (e ⟨n, hn⟩)).get (e ⟨n, hn⟩).2, (Option.some_get _).symm, ?_⟩
    rw [← h1 ⟨n, hn⟩]
    simpa [hp] using hB
  intro r s h
  exact propext ⟨key r s h, key s r (SameChain.symm h)⟩) c}

theorem measurableSet_someEntry {X : Type} [MeasurableSpace X] {B : Set X} (hB : MeasurableSet B) : MeasurableSet (someEntry B) := by
  show MeasurableSet {r : RawChain X | ∃ n p, r n = some p ∧ p.2 ∈ B}
  have e : {r : RawChain X | ∃ n p, r n = some p ∧ p.2 ∈ B} = ⋃ n, (fun r : RawChain X => r n) ⁻¹' (some '' (Prod.snd ⁻¹' B)) := by
    ext r
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, mem_image]
    exact ⟨fun ⟨n, p, h1, h2⟩ => ⟨n, p, h2, h1.symm⟩, fun ⟨n, p, h2, h1⟩ => ⟨n, p, h1.symm, h2⟩⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => measurable_pi_apply n (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, measurable_snd hB, rfl⟩))

/-- **Events of one surface.** -/
theorem chain_event (γ : ℝ) {A : Set HField} (hA : MeasurableSet A) : ∃ C : Set (Chain (Bead γ)), MeasurableSet C ∧
    ∀ h, (∀ t : ℝ, 0 < t → (chg γ hWin (mulChart t) h ∈ A ↔ h ∈ A)) → (plainBeads γ (RawChain.single h) ∈ C ↔ h ∈ A) := by
  refine ⟨someEntry (coreBead γ A), measurableSet_someEntry (measurableSet_coreBead γ hA), fun h hh => ?_⟩
  rw [← core_iff hh]
  show (∃ n p, (RawChain.single h).map (Bead.of γ) n = some p ∧ p.2 ∈ coreBead γ A) ↔ _
  constructor
  · rintro ⟨n, p, h1, h2⟩
    by_cases hn : n = 0
    · subst hn
      simp only [RawChain.map, RawChain.single, ite_true, Option.map_some, Option.some.injEq] at h1
      subst h1
      exact h2
    · simp [RawChain.map, RawChain.single, hn] at h1
  · intro h1
    exact ⟨0, (0, Bead.of γ h), by simp [RawChain.map, RawChain.single], h1⟩

/-! ## The chart with left length one -/

/-- The left length up to the distance `a`. -/
def left (γ : ℝ) (h : HField) (a : ℝ) : ℝ≥0∞ := bankLen γ h .left (Ioc 0 a)

/-- Left length one is attained at one place, and the left length follows dilations. -/
structure Gd (γ : ℝ) (h : HField) : Prop where
  root : ∃ x, IsRoot (left γ h) 1 x
  dil : ∀ s : ℝ, 0 < s → ∀ a, 0 < a → left γ (chg γ hWin (mulChart s) h) a = left γ h (s * a)

/-- The place with left length one, as an infimum over rational distances. -/
def place (γ : ℝ) (h : HField) : ℝ := (⨅ q : {q : ℚ // 0 < q}, if 1 < left γ h (q : ℚ) then ENNReal.ofReal (q : ℚ) else ⊤).toReal

theorem measurable_left (γ a : ℝ) : Measurable fun h => left γ h a := by
  have h := measurable_size γ (.len .left) a
  simp only [size_len] at h
  exact h

theorem measurable_place (γ : ℝ) : Measurable (place γ) :=
  (Measurable.iInf fun _ => Measurable.ite (measurableSet_lt measurable_const (measurable_left γ _)) measurable_const measurable_const).ennreal_toReal

theorem place_eq {h : HField} {x : ℝ} (hx : IsRoot (left γ h) 1 x) : place γ h = x := by
  have e : (⨅ q : {q : ℚ // 0 < q}, if 1 < left γ h (q : ℚ) then ENNReal.ofReal (q : ℚ) else ⊤) = ENNReal.ofReal x := by
    refine le_antisymm (le_of_forall_gt fun b hb => ?_) (le_iInf fun q => ?_)
    · obtain ⟨c, hc0, hc1, hc2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hb
      have hxc : x < c := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.pos.le).1 hc1
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hxc
      have hq0 : (0:ℝ) < q := hx.pos.trans hq1
      refine lt_of_le_of_lt (iInf_le _ ⟨q, by exact_mod_cast hq0⟩) ?_
      rw [ite_eq_left ((hx.lt q hq0).1 hq1)]
      exact (ENNReal.ofReal_le_ofReal hq2.le).trans_lt hc2
    · split_ifs with h1
      · exact ENNReal.ofReal_le_ofReal ((hx.lt _ (by exact_mod_cast q.2)).2 h1).le
      · exact le_top
  rw [place, e, ENNReal.toReal_ofReal hx.pos.le]

/-- The same place, and one if it is not positive. -/
def place' (γ : ℝ) (h : HField) : ℝ := if 0 < place γ h then place γ h else 1

theorem place'_pos (γ : ℝ) (h : HField) : 0 < place' γ h := by
  unfold place'
  split_ifs with h1
  exacts [h1, one_pos]

theorem measurable_place' (γ : ℝ) : Measurable (place' γ) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_place γ)) (measurable_place γ) measurable_const

theorem place'_eq {h : HField} {x : ℝ} (hx : IsRoot (left γ h) 1 x) : place' γ h = x := by
  unfold place'
  rw [place_eq hx, ite_eq_left hx.pos]

/-- The field in the chart with left length one. -/
def gauged (γ : ℝ) (h : HField) : HField := chg γ hWin (mulChart (place' γ h)) h

/-- A random dilation is Borel. -/
theorem measurable_rand (γ : ℝ) {r : HField → ℝ} (h0 : ∀ h, 0 < r h) (hr : Measurable r) :
    Measurable fun q : HField × HField => chg γ hWin (mulChart (r q.2)) q.1 := by
  have hz : ∀ z : ℂ, Measurable fun h : HField => mulChart (r h) z := fun z => by
    have h1 : Measurable fun h : HField => ((r h : ℝ) : ℂ) := Complex.measurable_ofReal.comp hr
    exact h1.mul_const z
  exact S05M6.measurable_chg_family γ (F := fun h : HField => mulChart (r h)) (fun h => conf_mul_half (h0 h)) fun z _ => hz z

theorem measurable_gauged (γ : ℝ) : Measurable (gauged γ) := by
  have h1 := measurable_rand γ (place'_pos γ) (measurable_place' γ)
  have h2 : Measurable fun h : HField => (h, h) := measurable_id.prodMk measurable_id
  have h3 := h1.comp h2
  exact h3

theorem gauged_eq {h : HField} {x : ℝ} (hx : IsRoot (left γ h) 1 x) : gauged γ h = chg γ hWin (mulChart x) h := by
  rw [gauged, place'_eq hx]

theorem unitChart_eq {h : HField} {x : ℝ} (hx : IsRoot (left γ h) 1 x) : unitChart γ (.len .left) h = chg γ hWin (mulChart x) h := by
  have e : (Anc.Gauge.len .left).size γ univ h = left γ h := funext fun a => size_len γ .left h a
  rw [unitChart, e, scaleOf_eq hx, rescale_eq]

theorem Gd.gauged_dil {h : HField} (H : Gd γ h) {s : ℝ} (hs : 0 < s) : gauged γ (chg γ hWin (mulChart s) h) = gauged γ h := by
  obtain ⟨x, hx⟩ := H.root
  rw [gauged_eq (hx.dil hs (H.dil s hs)), gauged_eq hx, chg_mul_mul γ (conf_mul_half hs) (conf_mul_half (div_pos hx.pos hs)), ← Complex.ofReal_mul,
    mul_div_cancel₀ x hs.ne']

/-- Events of the unit chart are events of the surface. -/
theorem unit_event (γ : ℝ) {E : Set HField} (hE : MeasurableSet E) : ∃ C : Set (Chain (Bead γ)), MeasurableSet C ∧
    ∀ h, Gd γ h → (plainBeads γ (RawChain.single h) ∈ C ↔ gauged γ h ∈ E) := by
  obtain ⟨C, hC, h1⟩ := chain_event γ (measurable_gauged γ hE)
  exact ⟨C, hC, fun h H => h1 h fun t ht => by rw [mem_preimage, mem_preimage, H.gauged_dil ht]⟩

/-- A dilation does not change the surface. -/
theorem plainBeads_dil (γ : ℝ) {s : ℝ} (hs : 0 < s) (h : HField) :
    plainBeads γ (RawChain.single (chg γ hWin (mulChart s) h)) = plainBeads γ (RawChain.single h) := by
  have e : Bead.of γ (chg γ hWin (mulChart s) h) = Bead.of γ h := by
    refine (Quot.sound ⟨s, hs, ?_⟩).symm
    exact Prod.ext rfl (funext fun i => i.elim0)
  unfold plainBeads
  congr 1
  funext n
  by_cases hn : n = 0 <;> simp [RawChain.map, RawChain.single, hn, e]

/-- **Thick wedges**: almost every field has the chart with left length one. -/
theorem ae_gd (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) : ∀ᵐ h ∂thickField γ W, Gd γ h := by
  obtain ⟨c1, c2⟩ := (S03S2.fields hγ).2.2.2.2.2.1 W hW
  filter_upwards [(S04L5.two_ends hγ).1 W hW, ae_area hγ c1, ae_edge hγ c2] with h h1 h4 h5
  refine ⟨root_grows (h1.2 .left) one_pos ENNReal.one_lt_top, fun s hs a _ => ?_⟩
  have h6 := size_dil hγ h4 h5 (.len .left) hs a
  simp only [size_len] at h6
  exact h6

end MoT.S13K
