import IGBlueprint.Lib.N32_3FinKeRun
import IGBlueprint.Lib.N32_3FinBase

/-!
# Node 32.3, step `KernelStep`: what the record of the complete rays determines

The record of `run` shows every ray moved by one common integer, the index of the first ray at its first exit. The ground index
of the first ray is taken at time zero, and the difference `kap` of the two integers depends on the first ray only. So the record
determines the rays and the differences of their ground indices (`det`), and everything which depends on these data only is
read from the record (`Fam.read`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N30_2Rec (entry entry_ofFn measurable_entry record_eq)
open IGBlueprint.Lib.N22_1Fin (Good StdAe)

/-- The index of a grounded ray at its first exit. -/
def kap (e : PlaneRay) : ℤ := e.index (e.exitTime (exhauster ⊤ 0))

theorem index_full {e : PlaneRay} (he : Nice e) (j : ℤ) (z : ℂ) :
    RayCut.index (around ⊤ z) (e.addIndex j).sequence .full = kap e + j := by
  have hA : around ⊤ z = ⊤ := N25_1Fin.around_top rfl z
  rw [hA]
  show ((e.addIndex j).sequence 0).index (Ray.endTime ⊤ (e.addIndex j).sequence 0) = _
  rw [he.endTime]
  have h1 : ((e.addIndex j).sequence 0).U (e.exitTime (exhauster ⊤ 0)) = (e.addIndex j).U (e.exitTime (exhauster ⊤ 0)) := by
    show (e.addIndex j).U (min (e.exitTime _) _) = _
    rw [min_self]
  rw [N26_1Fin.index_congr (e' := e.addIndex j) h1, N26_1Fin.index_addIndex]
  rfl

theorem good_seq {e : PlaneRay} (he : Nice e) (j : ℤ) (n : ℕ) : (e.addIndex j).sequence n ∈ Good := by
  rw [← PlaneTurn.sequence_addIndex e]
  exact N26_1Fin.good_addIndex (N29_7Fin.good_seq he n) j

theorem seq_add (e : PlaneRay) (i j : ℤ) : Ray.addIndex (e.addIndex i).sequence j = (e.addIndex (i + j)).sequence := by
  rw [← PlaneTurn.sequence_addIndex e, ← PlaneTurn.sequence_addIndex e, N30_2Rec.ray_addIndex_addIndex]

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {N : ℕ} [NeZero N] {u : Fin N → ℂ} {θ : Fin N → ℝ}
  {S : Fin N → PlaneField → Ray}

/-- The samples are the rays, and the integer of the record is the index of the first ray at its first exit. -/
structure Dat (k : ℝ) (F : WPField (sd k).r → PlaneRay) (u : Fin N → ℂ) (θ : Fin N → ℝ) (S : Fin N → PlaneField → Ray)
    (h : PlaneField) : Prop where
  nice : ∀ i, Nice (ray F (θ i) (u i) h)
  seq : ∀ i, S i h = ((ray F (θ i) (u i) h).addIndex (-(S i h).groundIndex)).sequence
  ori : (run k u θ S).origin h = kap (ray F (θ 0) (u 0) h) - (S 0 h).groundIndex

theorem Fam.dat (H : Fam k F u θ S) : ∀ᵐ h ∂plaw (sd k), Dat k F u θ S h := by
  filter_upwards [H.nice] with h h1
  refine ⟨fun i => (h1 i).1, fun i => (h1 i).2, ?_⟩
  have h2 : (run k u θ S).origin h = RayCut.index (around ⊤ (u 0)) (S 0 h) .full := by
    refine (N30_5FinFam.origin_first _ _ _ _ fun i => ?_).trans (ite_eq_left rfl)
    show RayCut.full ≠ .seed
    simp
  rw [h2]
  conv_lhs => rw [(h1 0).2]
  rw [index_full (h1 0).1, sub_eq_add_neg]

/-- The rays of a record, in codes. -/
def code (L : Reports N) (i : Fin N) : RayStd := encR (entry L i).2.2.2

theorem measurable_code : Measurable (code (N := N)) :=
  measurable_pi_iff.2 fun i => measurable_encR.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_entry (i : ℕ)))))

omit [NeZero N] in
theorem rec_eq (h : PlaneField) : (run k u θ S).R h = List.ofFn fun i : Fin N =>
    ((i, .full, true, Ray.addIndex (S i h) (-(run k u θ S).origin h)) : Fin N × RayCut × Bool × Ray) := by
  show Schedule.record _ _ _ _ _ = _
  rw [record_eq]
  rfl

theorem code_rec (h : PlaneField) (i : Fin N) :
    code ((run k u θ S).R h) i = encR (Ray.addIndex (S i h) (-(run k u θ S).origin h)) := by
  unfold code
  rw [rec_eq, entry_ofFn]

omit [NeZero N] in
theorem encR_inj {a b : Ray} (ha : ∀ n, a n ∈ Good) (hb : ∀ n, b n ∈ Good) (h : encR a = encR b) : a = b := by
  rw [← decR_encR ha, ← decR_encR hb, h]

/-- The same rays, and the same differences of the ground indices. -/
def Same (F : WPField (sd k).r → PlaneRay) (u : Fin N → ℂ) (θ : Fin N → ℝ) (S : Fin N → PlaneField → Ray)
    (x y : PlaneField) : Prop :=
  ∀ i, ray F (θ i) (u i) x = ray F (θ i) (u i) y ∧
    (S i x).groundIndex - (S 0 x).groundIndex = (S i y).groundIndex - (S 0 y).groundIndex

/-- **The record determines the rays and the differences of their integers.** -/
theorem det {x y : PlaneField} (hx : Dat k F u θ S x) (hy : Dat k F u θ S y)
    (h : code ((run k u θ S).R x) = code ((run k u θ S).R y)) : Same F u θ S x y := by
  have key : ∀ i, ray F (θ i) (u i) x = ray F (θ i) (u i) y ∧
      -(S i x).groundIndex + -(run k u θ S).origin x = -(S i y).groundIndex + -(run k u θ S).origin y := fun i => by
    have e : ∀ {h}, Dat k F u θ S h → Ray.addIndex (S i h) (-(run k u θ S).origin h) =
        ((ray F (θ i) (u i) h).addIndex (-(S i h).groundIndex + -(run k u θ S).origin h)).sequence := fun {h} hh => by
      conv_lhs => rw [hh.seq i]
      exact seq_add _ _ _
    have h1 := congrFun h i
    rw [code_rec, code_rec, e hx, e hy] at h1
    exact N29_9Fin.sequence_inj (hx.nice i) (hy.nice i) (encR_inj (good_seq (hx.nice i) _) (good_seq (hy.nice i) _) h1)
  have h0 := (key 0).2
  refine fun i => ⟨(key i).1, ?_⟩
  have := (key i).2
  omega

omit [NeZero N] in
theorem std_law (k : ℝ) : StdAe (plaw (sd k)) := by
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  exact N26_1Fin.stdAe_std _

omit [NeZero N] in
theorem Fam.rec_meas (H : Fam k F u θ S) : AEMeasurable (run k u θ S).R (plaw (sd k)) :=
  N30_2Rec.aemeasurable_record_all H.adapted

/-- **What depends on the rays and the differences of their integers only is read from the record.** -/
theorem Fam.read (H : Fam k F u θ S) {Y T : Type} [MeasurableSpace Y] [Nonempty Y] [MeasurableSpace T] [StandardBorelSpace T]
    {a : Y → T} {b : T → Y} (ha : Measurable a) (hb : Measurable b) {G : PlaneField → Y} (hG : AEMeasurable G (plaw (sd k)))
    (hba : ∀ᵐ x ∂plaw (sd k), b (a (G x)) = G x)
    (h : ∀ x y, Dat k F u θ S x → Dat k F u θ S y → Same F u θ S x y → G x = G y) :
    Recovers (plaw (sd k)) (run k u θ S).R G := by
  have hP := isProb_plaw (good H.flow)
  obtain ⟨g, hg, hge⟩ := N26_1Fin.inj_factor (std_law k) (measurable_code.comp_aemeasurable H.rec_meas) hG ha hb hba H.dat
    fun x hx y hy hxy => h x y hx hy (det hx hy hxy)
  exact ⟨H.rec_meas, g ∘ code, hg.comp measurable_code, hge.mono fun _ h => h.symm⟩

/-- **The rays are read from the record.** -/
theorem Fam.reads (H : Fam k F u θ S) : Reads (plaw (sd k)) (run k u θ S).R fun h i => ray F (θ i) (u i) h :=
  ⟨Fin N → RayStd, inferInstance, inferInstance, fun h => code ((run k u θ S).R h), {h | Dat k F u θ S h},
    ⟨H.rec_meas, code, measurable_code, ae_of_all _ fun _ => rfl⟩, H.dat, fun _ hx _ hy hxy => funext fun i => (det hx hy hxy i).1⟩

end IGBlueprint.Lib.N32_3Fin
