import IGBlueprint.Lib.N46_3FinTst
import IGBlueprint.Lib.N46_3FinCur
import IGBlueprint.Lib.N46_3FinEnd
import IGBlueprint.Lib.N46_3FinAsm

/-!
# Node 46.3: the separator is measurable; `MeasStep` from `GeoStep`

`Mf.sep_aem`: at a bounded end the separator is the value of a continuous path which passes the test at a dense sequence of times; the set of
these data is Borel, so its projection is measurable. `meas_of_geo`: the chain at a fixed time is measurable in the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib InwardLift
open IGBlueprint.Lib.N22_1Fin (StdAe)

/-- A continuous path with a sequence of times. -/
abbrev Pq := C(ℝ, ℝ) × (ℕ → ℝ)

local instance crS : MeasurableSpace C(ℝ, ℝ) := borel _
local instance crB : BorelSpace C(ℝ, ℝ) := ⟨rfl⟩

theorem meas_ev : Measurable fun y : C(ℝ, ℝ) × ℝ => y.1 y.2 := by
  have : Continuous fun y : C(ℝ, ℝ) × ℝ => y.1 y.2 := continuous_eval
  exact this.measurable

theorem meas_dense : MeasurableSet {q : ℕ → ℝ | DenseRange q} := by
  have e : {q : ℕ → ℝ | DenseRange q} = ⋂ a : ℚ, ⋂ b : ℚ, {q : ℕ → ℝ | (a : ℝ) < (b : ℝ) → ∃ n, (a : ℝ) < q n ∧ q n < (b : ℝ)} := by
    ext q
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro h a b hab
      obtain ⟨n, h1⟩ := h.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hab)
      exact ⟨n, h1.1, h1.2⟩
    · intro h x
      refine mem_closure_iff_nhds.2 fun V hV => ?_
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hV
      rw [Real.ball_eq_Ioo] at hb
      obtain ⟨a, a1, a2⟩ := exists_rat_btwn (show x - ε < x by linarith)
      obtain ⟨b, b1, b2⟩ := exists_rat_btwn (show x < x + ε by linarith)
      obtain ⟨n, h1, h2⟩ := h a b (a2.trans b1)
      exact ⟨q n, hb ⟨a1.trans h1, h2.trans b2⟩, n, rfl⟩
  rw [e]
  refine .iInter fun a => .iInter fun b => ?_
  exact measurableSet_setOfPred.2 (.imp measurable_const (.exists fun n => .and
    (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (measurable_pi_apply n)))
    (measurableSet_setOfPred.1 (measurableSet_lt (measurable_pi_apply n) measurable_const))))

variable {T : Type} [MeasurableSpace T] {d : T → InwardLift} {w v : T → ℝ → ℝ} {P : Measure T}

/-- **The separator is measurable.** -/
theorem Mf.sep_aem [IsFiniteMeasure P] (M : Mf d w) (hP : StdAe P) (hv : ∀ x, (d x).separator (w x) (v x)) (s : ℝ) : AEMeasurable (fun x => v x s) P := by
  let R : Unit → Set (T × Pq) := fun _ => ({z | Bornology.IsBounded ((d z.1).regionAt 0)} ∩ {z | DenseRange z.2.2}) ∩
    ⋂ n : ℕ, {z | Tst (d z.1) (imr (d z.1) (z.2.2 n)) (z.2.2 n) (w z.1 (z.2.2 n)) (z.2.1 (z.2.2 n))}
  have hR : ∀ i, MeasurableSet (R i) := fun _ => by
    refine ((measurable_fst M.bdd_meas).inter ((measurable_snd.comp measurable_snd) meas_dense)).inter (.iInter fun n => ?_)
    have h1 : Measurable fun z : T × Pq => z.2.2 n := (measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)
    exact (M.comp (φ := (Prod.fst : T × Pq → T)) measurable_fst).tst_meas (σ := fun z => z.2.2 n) h1
      (a := fun z => z.2.1 (z.2.2 n)) (meas_ev.comp ((measurable_fst.comp measurable_snd).prodMk h1))
  refine N48_6Fin.aem_codes hP (Y := Pq) hR (f₀ := fun x => vop (d x) (w x) s) (v := fun y => y.1 s)
    (meas_ev.comp (measurable_fst.prodMk measurable_const)) (M.vop_meas measurable_const).aemeasurable (ae_of_all _ fun x => ?_)
  have hval := M.val x
  have hc := (M.drv x).1
  obtain ⟨⟨-, h2, -⟩, -, h3⟩ := hv x
  have hvc : Continuous (v x) := continuousOn_univ.1 h2
  constructor
  · rintro - ⟨V, q⟩ ⟨⟨a1, a2⟩, a3⟩
    rcases h3 with ⟨b1, -⟩ | ⟨⟨b1, b2⟩, b3⟩
    · exact absurd a1 (b1 0)
    · have h4 : EqOn V (v x) (range q) := by
        rintro _ ⟨n, rfl⟩
        have h5 : Tst (d x) (imr (d x) (q n)) (q n) (w x (q n)) (V (q n)) := mem_iInter.1 a3 n
        rw [imr_eq hval hc b1] at h5
        exact (b3 _ _ ((tst_iff hval hc b1).1 h5)).symm
      exact congrFun (Continuous.ext_on a2 V.continuous hvc h4) s
  · intro hn
    rcases h3 with ⟨b1, b2⟩ | ⟨⟨b1, b2⟩, b3⟩
    · exact (vop_eq hval hc b1 (b2 s).1 (b2 s).2).symm
    · exfalso
      have hne : Nonempty {s | ∃ v, (d x).test s (w x s) v} := b2.nonempty.to_subtype
      let q : ℕ → ℝ := fun n => TopologicalSpace.denseSeq {s | ∃ v, (d x).test s (w x s) v} n
      have hq : DenseRange q := b2.denseRange_val.comp (TopologicalSpace.denseRange_denseSeq _) continuous_subtype_val
      refine hn () (⟨v x, hvc⟩, q) ⟨⟨b1 0, hq⟩, mem_iInter.2 fun n => ?_⟩
      obtain ⟨u, hu⟩ := (TopologicalSpace.denseSeq {s | ∃ v, (d x).test s (w x s) v} n).2
      show Tst (d x) (imr (d x) (q n)) (q n) (w x (q n)) (v x (q n))
      rw [imr_eq hval hc b1, b3 _ _ hu]
      exact (tst_iff hval hc b1).2 hu

theorem meas_unpk : Measurable unpack := by
  have hbs : BorelSpace Sph := PathMeasurable.sph_borel
  have hi : Function.Injective packed := fun a b h => N29_5Fin.pk_injective (OnePoint.coe_injective h)
  have he : MeasurableEmbedding packed := pack_cont.measurableEmbedding hi
  have hu : unpack = Function.extend packed id fun _ => Classical.epsilon fun _ : ℂ => False := by
    funext x
    by_cases hx : ∃ z, packed z = x
    · obtain ⟨z, rfl⟩ := hx
      rw [hi.extend_apply]
      exact hi (Classical.epsilon_spec (p := fun y => packed y = packed z) ⟨z, rfl⟩)
    · rw [Function.extend_apply' _ _ _ hx]
      unfold unpack
      congr 1; funext z
      exact propext ⟨fun h => hx ⟨z, h⟩, False.elim⟩
  rw [hu]; exact he.measurable_extend measurable_id measurable_const

open Classical in
/-- **The chain is measurable in the field.** -/
theorem meas_of_geo {K : ℝ} {p : Seed} {z : ℕ → ℂ} (hK : 8 ≤ K) (hp : p.sector K) (h : ∀ᵐ g ∂wpField p.r, Geo K p z g) : Mbl K p := by
  have hr := r_pos hp
  have := (N22_1Fin.isWPField_wpField hr).1
  have hc := curve_aem hK hp
  -- a set of full measure where everything is good
  let N := toMeasurable (wpField p.r) {g | ¬ (Geo K p z g ∧ highStrip K p g.rep = hc.mk _ g)}
  have hN0 : wpField p.r N = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.1 (h.and hc.ae_eq_mk)
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hgood : ∀ g ∉ N, Geo K p z g ∧ highStrip K p g.rep = hc.mk _ g := fun g hg => by
    by_contra h1; exact hg (subset_toMeasurable _ _ h1)
  have hae : ∀ᵐ g ∂wpField p.r, g ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  obtain ⟨g₀, hg₀⟩ := hae.exists
  let φ : WPField p.r → WPField p.r := fun g => if g ∈ N then g₀ else g
  have hφ : Measurable φ := Measurable.ite hNm measurable_const measurable_id
  have hφN : ∀ g, φ g ∉ N := fun g => by
    show (if g ∈ N then g₀ else g) ∉ N
    split_ifs with h1
    · exact hg₀
    · exact h1
  have M : Mf (fun g => strp K p (φ g)) (fun g => drv (strp K p (φ g))) := by
    refine ⟨fun t => ?_, fun g => (hgood _ (hφN g)).1.valid, fun g => (hgood _ (hφN g)).1.marks.1⟩
    have e : (fun g => (strp K p (φ g)).L t) = fun g => unpack ((hc.mk _ (φ g)).run (Real.exp t / (1 + Real.exp t))) := funext fun g => by
      rw [← (hgood _ (hφN g)).2]; rfl
    rw [e]
    exact meas_unpk.comp ((N1_1.measurable_run _).comp (hc.measurable_mk.comp hφ))
  have hv := M.sep_aem (std_wp hr (wpField p.r)) (v := fun g => sep (strp K p (φ g))) fun g => (hgood _ (hφN g)).1.marks.2
  have he : ∀ᵐ g ∂wpField p.r, φ g = g := hae.mono fun g hg => ite_eq_right hg
  refine ⟨hc, fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · refine (M.lift_meas (σ := fun _ => s) measurable_const).aemeasurable.congr (he.mono fun g hg => ?_)
    show (strp K p (φ g)).liftAt s = _
    rw [hg]
  · refine (M.reg_meas (σ := fun _ => s) measurable_const).aemeasurable.congr (he.mono fun g hg => ?_)
    show win ((strp K p (φ g)).regionAt s) = win ((strp K p g).regionAt s)
    rw [hg]
  · refine (M.drv_meas (σ := fun _ => s) measurable_const).aemeasurable.congr (he.mono fun g hg => ?_)
    show drv (strp K p (φ g)) s = drv (strp K p g) s
    rw [hg]
  · refine (hv s).congr (he.mono fun g hg => ?_)
    show sep (strp K p (φ g)) s = sep (strp K p g) s
    rw [hg]

/-- **Step 2 from step 1.** -/
theorem measStep_of (h1 : GeoStep) : MeasStep := fun K p hK hp => by
  obtain ⟨z, hz⟩ := exists_labels
  exact meas_of_geo hK hp (h1 K p z hK hp hz)

end IGBlueprint.Lib.N46_3Fin
