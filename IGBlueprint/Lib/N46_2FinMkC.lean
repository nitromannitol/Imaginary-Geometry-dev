import IGBlueprint.Lib.N46_2FinMkB
import IGBlueprint.Lib.N30_2FinC1Log
import IGBlueprint.Lib.N30_3FinSh

/-!
# Node 46.2: the glued mean

The corrections of `Frame.piece` are put together. `Frame.split`: the field modulo the period, the domain (empty off the event) and the
corrected field are a splitting in the plane in the sense of node 30.2 (`Pl`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N30_2FinC1 (Pl)

variable {p : Seed} {S : Sight p} {i : ℕ}

namespace Frame

variable (F : Frame S i) (q : ∀ k, Piece F k)

/-- The correction. -/
def cor (g : WPField p.r) : PlaneField := (q (pinIx (out (F.u (F.Z g))))).T g

/-- The mean, in the pin of the domain. -/
def mean (g : WPField p.r) : PlaneField := if g ∈ F.E then F.fld g + F.cor q g else g.rep

/-- The mean, in the pin of the plane. -/
def mean₀ (g : WPField p.r) : PlaneField := if g ∈ F.E then g.rep + F.cor q g else g.rep

def win' (g : WPField p.r) : Window := if g ∈ F.E then F.u (F.Z g) else ⊥

def rcd (g : WPField p.r) : Prop × Rec := if g ∈ F.E then (True, F.Z g) else (False, default)

def seen (g : WPField p.r) : (Prop × Rec) × PlaneField := (F.rcd g, F.mean q g)

theorem cor_eq {k : ℕ} {g : WPField p.r} (h : g ∈ F.Here k) : F.cor q g = (q k).T g := by
  unfold cor; rw [h.2.2]

theorem meas_cor : Measurable (F.cor q) := by
  have h : Measurable fun x : ℕ × WPField p.r => (q x.1).T x.2 := measurable_from_prod_countable_right fun k => (q k).mT
  exact h.comp (((measurable_pinIx.comp measurable_out).comp (F.mu.comp F.mZ)).prodMk measurable_id)

theorem meas_add {f g : WPField p.r → PlaneField} (hf : Measurable f) (hg : Measurable g) : Measurable fun x => f x + g x :=
  N2_3R.measurable_fld_iff.2 fun φ => ((N25_2.measurable_eval φ).comp hf).add ((N25_2.measurable_eval φ).comp hg)

theorem meas_mean (hr : 0 < p.r) : Measurable (F.mean q) :=
  Measurable.ite F.mE (meas_add (F.measurable_fld hr) (F.meas_cor q)) (N21_2Fin.measurable_rep hr)

theorem meas_mean₀ (hr : 0 < p.r) : Measurable (F.mean₀ q) :=
  Measurable.ite F.mE (meas_add (N21_2Fin.measurable_rep hr) (F.meas_cor q)) (N21_2Fin.measurable_rep hr)

theorem meas_rcd : Measurable F.rcd := Measurable.ite F.mE (measurable_const.prodMk F.mZ) measurable_const

theorem meas_seen (hr : 0 < p.r) : Measurable (F.seen q) := F.meas_rcd.prodMk (F.meas_mean q hr)

/-- The window is read from the record. -/
def winOf (x : Prop × Rec) : Window := if x.1 then F.u x.2 else ⊥

theorem meas_winOf : Measurable F.winOf :=
  Measurable.ite (measurableSet_setOfPred.2 measurable_fst) (F.mu.comp measurable_snd) measurable_const

theorem winOf_rcd (g : WPField p.r) : F.winOf (F.rcd g) = F.win' g := by
  unfold winOf rcd win'
  by_cases h : g ∈ F.E
  · simp only [h, ite_true]
  · simp only [h, ite_false]

theorem mean_shift (g : WPField p.r) : ∃ j : ℤ, F.mean q g = shift (F.mean₀ q g) (j * p.r) := by
  unfold mean mean₀
  by_cases h : g ∈ F.E
  · rw [ite_eq_left h, ite_eq_left h]
    refine ⟨pinInt p.r (pinIx (out (F.u (F.Z g)))) g.rep, ?_⟩
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply]
    show shift g.rep _ φ + F.cor q g φ = g.rep φ + F.cor q g φ + _
    rw [N25_2Pin.shift_apply]; ring
  · rw [ite_eq_right h, ite_eq_right h]
    refine ⟨0, N25_2.fld_ext fun φ => ?_⟩
    rw [N25_2Pin.shift_apply]; simp

theorem dif_eq (g : WPField p.r) (φ : PlaneTest) : (g.rep - F.mean₀ q g) φ = if g ∈ F.E then -(F.cor q g φ) else 0 := by
  unfold mean₀
  split_ifs with h
  · show g.rep φ - (g.rep φ + F.cor q g φ) = _; ring
  · show g.rep φ - g.rep φ = _; ring

theorem win_adm (g : WPField p.r) : ∀ k, g ∈ F.Here k → LQGMetric.ZBAdmissible (F.win' g) := fun k h => by
  unfold win'; rw [ite_eq_left h.1]
  exact InteractingSLE.GFF.zbAdmissible_mono (pin_site h.2) (adm_site h.2.1.1)

theorem bot_adm : LQGMetric.ZBAdmissible (⊥ : Window) :=
  LQGMetric.zbAdmissible_of_isBounded (U := (⊥ : TopologicalSpace.Opens ℂ)) Bornology.isBounded_empty

theorem ae_adm : ∀ᵐ g ∂wpField p.r, LQGMetric.ZBAdmissible (F.win' g) := by
  filter_upwards [F.here_cover] with g h
  by_cases hg : g ∈ F.E
  · obtain ⟨k, hk⟩ := h.1 hg; exact F.win_adm g k hk
  · unfold win'; rw [ite_eq_right hg]; exact bot_adm

/-- The Green form of the domain, as a function of the information. -/
theorem green_seen (φ : PlaneTest) : Measurable[observed (F.seen q)] fun g => charGaussian 0 (greenCov (points (F.win' g)) φ φ) := by
  have h1 : Measurable fun x : (Prop × Rec) × PlaneField => charGaussian 0 (greenCov (points (F.winOf x.1)) φ φ) := by
    have h2 : Continuous fun s : ℝ => charGaussian 0 s := by unfold charGaussian; fun_prop
    exact h2.measurable.comp ((N25_4Fin.measurable_gc φ).comp (F.meas_winOf.comp measurable_fst))
  have h3 : Measurable[observed (F.seen q)] (F.seen q) := comap_measurable _
  have h4 := h1.comp h3
  have h5 : (fun g => charGaussian 0 (greenCov (points (F.win' g)) φ φ)) =
      (fun x : (Prop × Rec) × PlaneField => charGaussian 0 (greenCov (points (F.winOf x.1)) φ φ)) ∘ F.seen q := by
    funext g
    show _ = charGaussian 0 (greenCov (points (F.winOf (F.rcd g))) φ φ)
    rw [F.winOf_rcd]
  rw [h5]; exact h4

theorem green_int (φ : PlaneTest) (hr : 0 < p.r) (q : ∀ k, Piece F k) :
    Integrable (fun g => charGaussian 0 (greenCov (points (F.win' g)) φ φ)) (wpField p.r) := by
  have hWp := (N22_1Fin.isWPField_wpField hr).1
  refine Integrable.of_bound ((F.green_seen q φ).mono (measurable_iff_comap_le.1 (F.meas_seen q hr)) le_rfl).aestronglyMeasurable 1 ?_
  filter_upwards [F.ae_adm] with g hg
  have h1 := green_nonneg hg φ
  unfold charGaussian
  rw [Complex.norm_exp]
  refine Real.exp_le_one_iff.2 ?_
  simp
  linarith

/-- **The conditional law of the difference.** -/
theorem green (hr : 0 < p.r) (φ : PlaneTest) : (wpField p.r)[fun g => cis ((g.rep - F.mean₀ q g) φ) | observed (F.seen q)] =ᵐ[wpField p.r]
    fun g => charGaussian 0 (greenCov (points (F.win' g)) φ φ) := by
  have hWp := (N22_1Fin.isWPField_wpField hr).1
  have hsm := F.meas_seen q hr
  have hle := measurable_iff_comap_le.1 hsm
  have hci : ∀ f : WPField p.r → ℝ, Measurable f → Integrable (fun g => cis (f g)) (wpField p.r) := fun f hf =>
    Integrable.of_bound (N25_1Fin.measurable_cis.comp hf).aestronglyMeasurable 1
      (ae_of_all _ fun g => by unfold cis; exact (Complex.norm_exp_ofReal_mul_I _).le)
  have hdm : Measurable fun g : WPField p.r => (g.rep - F.mean₀ q g) φ :=
    ((N25_2.measurable_eval φ).comp (N21_2Fin.measurable_rep hr)).sub ((N25_2.measurable_eval φ).comp (F.meas_mean₀ q hr))
  have hh := @glue (WPField p.r) (Option ℕ) (observed (F.seen q)) _ (wpField p.r) _ _ univ hle
    (fun o => o.elim (observed (F.seen q)) fun k => (q k).H) (fun o => by cases o; exacts [hle, (q _).mH])
    (fun o => o.elim F.Eᶜ F.Here) (by
      filter_upwards [F.here_cover] with g h
      refine iff_of_true (mem_univ _) ?_
      by_cases hg : g ∈ F.E
      · obtain ⟨k, hk⟩ := h.1 hg; exact ⟨some k, hk⟩
      · exact ⟨none, hg⟩) (fun o => by cases o; exacts [F.mE.compl, F.meas_here _])
    (fun k l h => by
      cases k <;> cases l
      · exact absurd rfl h
      · exact Set.disjoint_left.2 fun g h1 h2 => h1 h2.1
      · exact Set.disjoint_left.2 fun g h1 h2 => h2 h1.1
      · exact F.here_disj fun h' => h (congrArg some h'))
    (fun o D hD => by
      obtain ⟨B, hB, rfl⟩ := hD
      cases o with
      | none =>
        refine ⟨_, ⟨B ∩ {x | ¬ x.1.1}, hB.inter (measurableSet_setOfPred.2 (measurable_fst.comp measurable_fst)).compl, rfl⟩, ae_of_all _ fun g => ?_⟩
        show F.seen q g ∈ B ∧ g ∉ F.E ↔ F.seen q g ∈ B ∧ ¬ (F.rcd g).1
        refine and_congr_right fun _ => not_congr ?_
        unfold rcd; split_ifs with h
        · exact iff_of_true h trivial
        · exact iff_of_false h id
      | some k =>
        refine ⟨_, (q k).known ((fun x : Rec × PlaneField => ((True, x.1), x.2)) ⁻¹' B)
          (((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hB), ae_of_all _ fun g => ?_⟩
        show F.seen q g ∈ B ∧ g ∈ F.Here k ↔ g ∈ F.Here k ∧ ((True, F.Z g), F.fld g + (q k).T g) ∈ B
        rw [and_comm]
        refine and_congr_right fun h => ?_
        unfold seen rcd mean
        rw [ite_eq_left h.1, ite_eq_left h.1, F.cor_eq q h])
    (fun g => cis ((g.rep - F.mean₀ q g) φ)) (fun g => charGaussian 0 (greenCov (points (F.win' g)) φ φ))
    (fun o => o.elim (fun _ => 1) fun k g => cis (-((q k).T g φ))) (hci _ hdm)
    (fun o => by
      cases o
      · exact integrable_const _
      · exact hci _ ((N25_2.measurable_eval φ).comp (q _).mT).neg)
    (fun o => ae_of_all _ fun g hg => by
      rw [F.dif_eq]
      cases o with
      | none => rw [ite_eq_right hg]; simp [cis]
      | some k => rw [ite_eq_left hg.1, F.cor_eq q hg]; rfl)
    (F.green_int φ hr q) ((F.green_seen q φ).aestronglyMeasurable)
    (fun o => by
      cases o with
      | none =>
        refine ae_of_all _ fun g hg => ?_
        have h1 : F.win' g = ⊥ := ite_eq_right hg
        have h2 := condExp_const (μ := wpField p.r) hle (1 : ℂ)
        rw [h1]
        refine (congrFun h2 g).trans ?_
        show 1 = charGaussian 0 (greenCov ∅ φ φ)
        rw [N29_8Plane.greenCov_empty]; simp [charGaussian]
      | some k =>
        filter_upwards [(q k).law φ] with g h hg
        have h1 : F.win' g = F.u (F.Z g) := ite_eq_left hg.1
        rw [h1]; exact h hg)
  rwa [Measure.restrict_univ] at hh

/-- **The splitting.** -/
theorem split (hr : 0 < p.r) : Pl (observed (F.seen q)) (wpField p.r) p.r (fun g => g.rep) (F.mean₀ q) F.win' := by
  have hsm := F.meas_seen q hr
  have hs : Measurable[observed (F.seen q)] (F.seen q) := comap_measurable _
  refine ⟨hr, measurable_iff_comap_le.1 hsm, ⟨(N21_2Fin.measurable_rep hr).aemeasurable, (N30_3FinSh.plane_law hr).symm⟩, F.ae_adm,
    ⟨?_, fun B hB => ⟨_, (F.meas_winOf.comp (measurable_fst.comp hs)) hB, ae_of_all _ fun g => ?_⟩⟩,
    (F.meas_mean₀ q hr).aemeasurable, ⟨?_, fun B hB => ⟨_, (((N25_2Pin.measurable_canon p.r).comp (measurable_snd.comp hs)) hB),
      ae_of_all _ fun g => ?_⟩⟩, ?_, aemeasurable_const, fun B _ => ?_, fun φ => F.green q hr φ⟩
  · refine ((F.meas_winOf.comp F.meas_rcd).aemeasurable (μ := wpField p.r)).congr (ae_of_all _ F.winOf_rcd)
  · show F.win' g ∈ B ↔ F.winOf (F.rcd g) ∈ B
    rw [F.winOf_rcd]
  · have h1 : (Gauge.turns p.r).pin ∘ F.mean₀ q = N25_2Pin.canon p.r ∘ F.mean₀ q := funext fun g => N25_2Pin.pin_turns top_ne hr _
    show AEMeasurable ((Gauge.turns p.r).pin ∘ F.mean₀ q) _
    rw [h1]; exact ((N25_2Pin.measurable_canon p.r).comp (F.meas_mean₀ q hr)).aemeasurable
  · show (Gauge.turns p.r).pin (F.mean₀ q g) ∈ B ↔ N25_2Pin.canon p.r (F.mean q g) ∈ B
    obtain ⟨j, hj⟩ := F.mean_shift q g
    rw [hj, ← N25_2Pin.pin_turns top_ne hr, N25_2Pin.pin_turns_shift top_ne hr]
  · filter_upwards [ae_all_iff.2 fun k => (q k).harm, F.here_cover] with g h1 h2
    unfold mean₀ win'
    by_cases h : g ∈ F.E
    · obtain ⟨k, hk⟩ := h2.1 h
      rw [ite_eq_left h, ite_eq_left h, F.cor_eq q hk]
      exact h1 k hk
    · rw [ite_eq_right h, ite_eq_right h]
      refine ⟨fun _ => 0, fun _ h => h.elim, fun φ hφ => ?_⟩
      have h3 : φ = 0 := DFunLike.coe_injective (tsupport_eq_empty_iff.1 (subset_empty_iff.1 hφ))
      have h4 : g.rep (show PlaneTest from φ) = 0 := (congrArg g.rep h3).trans (map_zero g.rep)
      exact h4.trans (by simp)
  · by_cases h0 : (0 : PlaneField) ∈ B
    · exact ⟨univ, MeasurableSet.univ, .of_forall fun _ => iff_of_true h0 (mem_univ _)⟩
    · exact ⟨∅, @MeasurableSet.empty _ (observed (F.seen q)), .of_forall fun _ => iff_of_false h0 (notMem_empty _)⟩

end Frame

end IGBlueprint.Lib.N46_2Fin
