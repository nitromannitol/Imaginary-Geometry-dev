import IGBlueprint.Lib.N37_2FinKer
import IGBlueprint.Lib.N30_2Fin

/-!
# Node 37.2: the integer of the second ray from an early part of the two rays

`pair_read`: up to a fixed early time, the shapes of the two rays without their integers determine the difference of the
integers (node 30.2, the common seed). `Nm q g`: the ray up to `q` with integer zero at `q`; it does not change when the ray is
turned (`nm_turn`) or stopped later (`nm_cut`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N30_2Rec N30_2Meas N30_3Fin N30_3FinAdv N30_3FinTd N30_4Fin N30_4FinJoi
  N30_4FinCur

section
variable {n l : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}

/-- A fixed time, or the end of a level before it, is a stop after every run. -/
theorem kn_sg [NeZero n] {r : SurveyRun d l Ω} (hr : Geo P r) (i : Fin n) (k : ℕ) (s₀ : ℝ) :
    Kn P r (fun _ => i) fun x => .cut (sg d r.γ i k s₀ x) := by
  refine ⟨⟨hr.meas, fun _ => i, measurable_const, ae_of_all _ fun _ => rfl⟩,
    (Rd.const False).congr (ae_of_all _ fun x => by simp), fun t => ?_, ae_of_all _ fun x => by simp,
    ae_live (h := r.h) hr.1 sg_le⟩
  by_cases h0 : s₀ ≤ t
  · refine (Rd.const True).congr (ae_of_all _ fun x => iff_of_true trivial (Or.inr ?_))
    exact (min_le_left _ _).trans h0
  · refine (rd_en (i := i) (k := k) (r := r) hr.1 t).congr (ae_of_all _ fun x => ?_)
    show En d r.γ i k x ≤ t ↔ Bef (.cut (sg d r.γ i k s₀ x)) t
    simp only [Bef, reduceCtorEq, false_or, tcv, sg, min_le_iff, h0]

end

/-- The ray up to `q`, with integer zero at `q`. -/
def Nm (q : ℝ) (g : Ray) : Ray := fun k => (onGood (fun e => e.absolute q) (g k)).addIndex (-idxv (evalU (g 0, q)))

theorem measurable_nm (q : ℝ) : Measurable (Nm q) := by
  have h2 : Measurable fun g : Ray => idxv (evalU (g 0, q)) :=
    measurable_idxv.comp (measurable_evalU.comp ((measurable_pi_apply 0).prodMk measurable_const))
  have h3 : Measurable (onGood fun e : PlaneRay => e.absolute q) := measurable_onGood (measurable_absolute q)
  exact Measurable.of_eval fun k => measurable_addIndexP.comp (h2.neg.prodMk (h3.comp (measurable_pi_apply k)))

theorem evalU_good {e : PlaneRay} (h : e ∈ Good) (q : ℝ) : evalU (e, q) = e.U q := by
  unfold evalU; exact ite_eq_left ⟨h.1, h.2.1⟩

theorem nm_good {g : Ray} (h : ∀ k, g k ∈ Good) (q : ℝ) :
    Nm q g = fun k => ((g k).absolute q).addIndex (-idxv ((g 0).U q)) := by
  funext k
  unfold Nm onGood
  rw [ite_eq_left (h k), evalU_good (h 0)]

theorem nm_turn {g : Ray} (h : ∀ k, g k ∈ Good) (q : ℝ) (i : ℤ) : Nm q (g.addIndex i) = Nm q g := by
  rw [nm_good h, nm_good (g := g.addIndex i) fun k => ⟨(h k).1.add continuous_const, (h k).2.1, (h k).2.2⟩]
  funext k
  show (((g k).absolute q).addIndex i).addIndex (-idxv ((g 0).U q + i * fullTurn)) = _
  rw [N25_1Fin.addIndex_addIndex, idxv_add_int]
  congr 1; ring

theorem nm_cut {g : Ray} (h : ∀ k, g k ∈ Good) {q s : ℝ} (hq : q ≤ s) : Nm q ((RayCut.cut s).sample g) = Nm q g := by
  rw [nm_good h, nm_good (g := (RayCut.cut s).sample g) fun k => good_absolute (h k) s]
  funext k
  show (((g k).absolute s).absolute q).addIndex (-idxv ((g 0).U (min s q))) = _
  rw [N22_1Fin.absolute_absolute _ hq, min_eq_right hq]

variable {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω]
variable {d : ConeSample p U Ω} {m : ℂ → ℝ} {P : Measure Ω} {S : Ω → RayCut}

/-- Both rays up to an early time. -/
def pr (d : ConeSample p U Ω) (m : ℂ → ℝ) (q : ℝ) : SurveyRun (sv d m) 2 Ω :=
  snocRun (run1 (d := sv d m) d.h d.γ 0 0 q) (fun _ => 1) fun x => .cut (sg (sv d m) d.γ 1 0 q x)

theorem geo_pr (hd : d.valid P m) (q : ℝ) : Geo P (pr d m q) :=
  (kn_sg (r := run1 (d := sv d m) d.h d.γ 0 0 q) (geo1 (samples_sv hd)) 1 0 q).geo (geo1 (samples_sv hd))

/-- **The difference of the integers at an early time is read from the shapes.** -/
theorem pair_read (hd : d.valid P m) (q : ℝ) : ∃ g : Reports 2 → ℤ, Measurable g ∧ ∀ᵐ x ∂P,
    q ≤ Ray.endTime U (d.γ x 0) 0 → q ≤ Ray.endTime U (d.γ x 1) 0 →
    g [(1, .cut q, false, Nm q (d.second x)), (0, .cut q, false, Nm q (d.first x))] =
      idxv ((d.γ x 1 0).U q) - idxv ((d.γ x 0 0).U q) := by
  have hU : (sv d m).b.U ≠ ⊤ := ne_top hd
  obtain ⟨h1, h2, h3⟩ := geo_pr hd q
  obtain ⟨-, g, hg, hge⟩ := (N30_2Fin.n30_2_of P (pr d m q) ⟨h1, Or.inl h2⟩ h3).2 1 0
  refine ⟨g, hg, ?_⟩
  filter_upwards [hge, ae_rgl hd, (ae_rg hd).2] with x hx hr hR h0 h1
  have hG : ∀ i k, d.γ x i k ∈ Good := fun i k => ((hR i).adm k).good
  have e0 : (pr d m q).s x 0 = ⟨0, .cut q, false⟩ := by
    show (⟨0, .cut (min q (Ray.endTime (around (sv d m).b.U ((sv d m).z 0)) (d.γ x 0) 0)), false⟩ : Request 2) = _
    rw [around_z, min_eq_left h0]
  have e1 : (pr d m q).s x 1 = ⟨1, .cut q, false⟩ := by
    show (⟨1, .cut (min q (Ray.endTime (around (sv d m).b.U ((sv d m).z 1)) (d.γ x 1) 0)), false⟩ : Request 2) = _
    rw [around_z, min_eq_left h1]
  have ei : ∀ i, (⟨i, .cut q, false⟩ : Request 2).index (sv d m).b.U (sv d m).z (d.γ x) = idxv ((d.γ x i 0).U q) := fun i => by
    show (RayCut.cut q).index (around (sv d m).b.U ((sv d m).z i)) (d.γ x i) = _
    rw [around_z, idx_cut (hr i)]
  have hp : (pr d m q).pairData 1 0 x =
      [(1, .cut q, false, Nm q (d.second x)), (0, .cut q, false, Nm q (d.first x))] := by
    show Request.report (sv d m).b.U (sv d m).z (d.γ x) [(pr d m q).s x 1, (pr d m q).s x 0] .geometric = _
    rw [e0, e1, report_geo, List.map_cons, List.map_cons, List.map_nil, ei, ei]
    show [(1, RayCut.cut q, false, ite _ _ _), (0, RayCut.cut q, false, ite _ _ _)] = _
    rw [ite_eq_right (by simp), nm_good (g := d.second x) (hG 1), nm_good (g := d.first x) (hG 0)]
    rfl
  rw [← hp, hx]
  have ho : (pr d m q).origin x = 0 := origin_zero hU _ _ _
  have a0 : (pr d m q).active x 0 := by show ((pr d m q).s x 0).atCut ≠ .seed; rw [e0]; simp
  have a1 : (pr d m q).active x 1 := by show ((pr d m q).s x 1).atCut ≠ .seed; rw [e1]; simp
  rw [ite_eq_left ⟨a1, a0, rfl⟩]
  unfold SurveyRun.J
  rw [ite_eq_left a1, ite_eq_left a0, ho, e0, e1]
  show Request.index _ _ _ (d.γ x) - 0 - (Request.index _ _ _ (d.γ x) - 0) = _
  rw [ei, ei]; ring

end IGBlueprint.Lib.N37_2Fin
