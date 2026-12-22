import IGBlueprint.Lib.N30_3FinTdB
import IGBlueprint.Lib.N30_4FinRel

/-!
# Node 30.4, `OneMoreJoin`: cuts which are decided by the older record and the ray

`ct`: the entry of a request, cut at an earlier time. `Kn P r l a`: the cut `a` of one more request
with the label `l` is decided by the record of `r` and the ray up to the cut. `Kn.recovers`: the record
with a later cut gives the record with this one. `Kn.geometric`: such a request is geometric.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinJoi

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_3FinTd

variable {n m m' : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}
  {r : SurveyRun d m Ω} {l : Ω → Fin n} {a b c : Ω → RayCut}

/-! ### A time from its comparison with the rationals -/

theorem exists_real {X : Type} [MeasurableSpace X] {E : ℚ → Set X} (hE : ∀ q, MeasurableSet (E q)) :
    ∃ f : X → ℝ, Measurable f ∧ ∀ y (t : ℝ), (∀ q, y ∈ E q ↔ t ≤ q) → f y = t := by
  let e : ℝ → ℚ → Bool := fun t q => decide (t ≤ q)
  have he : Measurable e := measurable_pi_iff.2 fun q =>
    measurable_to_bool (by
      have : (fun t : ℝ => e t q) ⁻¹' {true} = Iic (q : ℝ) := by ext t; simp [e]
      rw [this]; exact measurableSet_Iic)
  have hi : Function.Injective e := by
    intro s t hst
    by_contra hne
    wlog hlt : s < t generalizing s t
    · exact this hst.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    have h3 : decide (s ≤ (q : ℝ)) = decide (t ≤ (q : ℝ)) := congrFun hst q
    rw [decide_eq_true h1.le, eq_comm, decide_eq_true_iff] at h3
    exact absurd h3 (not_le.2 h2)
  obtain ⟨g, hg, hge⟩ := (he.measurableEmbedding hi).exists_measurable_extend measurable_id fun _ => ⟨0⟩
  refine ⟨fun y => g fun q => decide (y ∈ E q), hg.comp (measurable_pi_iff.2 fun q => measurable_to_bool ?_),
    fun y t h => ?_⟩
  · convert hE q using 1
    ext y; simp
  · have : (fun q => decide (y ∈ E q)) = e t := funext fun q => decide_eq_decide.2 (h q)
    show g _ = t
    rw [this]
    exact congrFun hge t

/-! ### The entry of an earlier cut -/

/-- The entry `q.2`, cut at the time `q.1`. -/
def ct (U : Window) (z : Fin n → ℂ) (q : ℝ × Entry n) : Entry n :=
  geo U z ((q.2.1, .cut q.1, true, fun k => N27_3K2.absR (q.1, q.2.2.2.2 k)), false)

theorem measurable_ct (U : Window) (z : Fin n → ℂ) : Measurable (ct U z) := by
  have h1 : Measurable fun q : ℝ × Entry n => q.2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  refine (measurable_geo U z).comp (Measurable.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_cutOf.comp measurable_fst).prodMk (measurable_const.prodMk ?_))) measurable_const)
  exact measurable_pi_iff.2 fun k => N27_3K2.meas_absR.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp h1))

theorem ct_eq {U : Window} {z : Fin n → ℂ} {p : Seed} {g : Fin n → Ray}
    (hN : ∀ i, Rg p (around U (z i)) (g i)) {i : Fin n} {s t : ℝ} (h : s ≤ t) (b b' : Bool) :
    ct U z (s, rep1 U z g .geometric 0 ⟨i, .cut t, b⟩) = rep1 U z g .geometric 0 ⟨i, .cut s, b'⟩ := by
  set ix := Request.index ⟨i, .cut t, b⟩ U z g with hix
  rw [rep1_geo_ref 0 ix ⟨i, .cut s, b'⟩, geo_rep1 hN ix ⟨i, .cut s, b'⟩ .geometric]
  show geo U z (_, false) = geo U z (_, false)
  refine congrArg (fun e => geo U z (e, false)) (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
  show (fun k => N27_3K2.absR (s, ((g i k).absolute t).addIndex (-ix))) =
    fun k => ((g i k).absolute s).addIndex (-ix)
  funext k
  rw [N27_3K2.absR_eq (r := (s, ((g i k).absolute t).addIndex (-ix)))
    (good_addIndex (good_absolute ((hN i).adm k).good t) _)]
  show (((g i k).absolute t).absolute s).addIndex (-ix) = _
  rw [N22_1Fin.absolute_absolute _ h]

/-- The record with one more request is measurable. -/
theorem aem_rec (hs : d.samples P r.h r.γ) (hr : AEMeasurable r.Z P) (hl : AEMeasurable l P)
    (hc : AEMeasurable c P) : AEMeasurable (snocRun r l c).Z P := by
  obtain ⟨hγ, hrg⟩ := N30_2FinG.ae_rays hs
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  obtain ⟨x₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have : NeZero n := ⟨fun h => (h ▸ l x₀).elim0⟩
  obtain ⟨F, hF, hFe⟩ := N30_2FinG.exists_state d.b.U d.z (n := n) 1
  have h1 : AEMeasurable (fun x => entry (N30_2FinG.toGeo d.b.U d.z
      (F (r.γ x, fun _ => ⟨l x, c x, false⟩)).1) 0) P :=
    (measurable_entry 0).comp_aemeasurable ((N30_2FinG.measurable_toGeo _ _).comp_aemeasurable
      (measurable_fst.comp_aemeasurable (hF.comp_aemeasurable (hγ.prodMk (aemeasurable_pi_iff.2 fun _ =>
        (measurable_mk false).comp_aemeasurable (hl.prodMk hc))))))
  have h2 : AEMeasurable (fun x => rep1 d.b.U d.z (r.γ x) .geometric 0 ⟨l x, c x, false⟩) P := by
    refine h1.congr ?_
    filter_upwards [hrg] with x hx
    rw [hFe _ (N30_2FinG.gfam_of_rg hx)]
    show entry (N30_2FinG.toGeo d.b.U d.z (Request.report d.b.U d.z (r.γ x) _ .all)) 0 = _
    rw [← N30_2FinG.report_geo hx, report_geometric]
    simp [entry, rep1, Request.shows]
  exact (measurable_append (f := fun q : Reports n × Entry n => q.1) (g := fun q => q.2) measurable_fst
    measurable_snd).comp_aemeasurable (hr.prodMk h2) |>.congr (ae_of_all _ fun x => (Z_snoc x).symm)

/-! ### Cuts decided by the past -/

/-- The cut is decided by the older record and the ray up to the cut. -/
structure Kn (P : Measure Ω) (r : SurveyRun d m Ω) (l : Ω → Fin n) (a : Ω → RayCut) : Prop where
  lab : Recovers P r.Z l
  seed : Rd P r.Z {x | a x = .seed}
  time : ∀ t : ℝ, Rd P (snocRun r l fun _ => .cut t).Z {x | Bef (a x) t}
  full : ∀ᵐ x ∂P, a x ≠ .full
  valid : ∀ᵐ x ∂P, (a x).valid (around d.b.U (d.z (l x))) (r.γ x (l x))

omit [MeasurableSpace Ω] in
/-- The record used in the rule for a time `t`. -/
theorem now_eq (x : Ω) (t : ℝ) (b : Bool) :
    Request.report d.b.U d.z (r.γ x) (List.ofFn (r.s x) ++ [⟨l x, .cut t, b⟩]) .geometric =
      (snocRun r l fun _ => .cut t).Z x := by
  rw [report_snoc, Z_snoc]; rfl

theorem Kn.of_geometric (hg : (snocRun r l a).geometric P) (hc : (snocRun r l a).compact P) : Kn P r l a := by
  obtain ⟨-, -, hv, ⟨ho, f, hf, hfe⟩, -, ht⟩ := adapted_snoc.1 hg
  have hfull : ∀ᵐ x ∂P, a x ≠ .full := hc.mono fun x hx => by
    have h1 := hx (Fin.last m); rw [snoc_last] at h1; exact h1
  refine ⟨⟨ho, fun L => (f L).1, measurable_fst.comp hf, hfe.mono fun x hx => congrArg Prod.fst hx⟩,
    ⟨{L | (f L).2 = true}, (measurable_snd.comp hf) (measurableSet_singleton true), hfe.mono fun x hx => ?_⟩,
    fun t => ?_, hfull, hv⟩
  · have h1 : (f (r.Z x)).2 = decide (a x = .seed) := congrArg Prod.snd hx
    show a x = .seed ↔ (f (r.Z x)).2 = true
    rw [h1, decide_eq_true_iff]
  · obtain ⟨C, hC, hCe⟩ := known_iff.1 (ht t)
    refine ⟨C, hC, ?_⟩
    filter_upwards [hCe, hfull] with x h1 h2
    rw [← now_eq x t true]
    exact (byTime_iff h2 t).symm.trans h1

/-- **Such a request is geometric.** -/
theorem Kn.geometric (hr : r.geometric P) (h : Kn P r l a) (hZ : AEMeasurable (snocRun r l a).Z P) :
    (snocRun r l a).geometric P := by
  obtain ⟨-, f, hf, hfe⟩ := h.lab
  have hn : NeZero n := ⟨fun h => (h ▸ f []).elim0⟩
  obtain ⟨S, hS, hSe⟩ := h.seed
  have ha : AEMeasurable a P := by
    refine (((measurable_fst.comp measurable_snd).comp (measurable_entry m)).comp_aemeasurable hZ).congr
      (ae_of_all _ fun x => ?_)
    show (entry ((snocRun r l a).Z x) m).2.1 = a x
    rw [Z_snoc, entry_Z]; rfl
  refine adapted_snoc.2 ⟨aemeasurable_pi_iff.2 fun j => ?_, hr.2, h.valid, ⟨aemeasurable_record_geometric hr,
    fun L => (f L, decide (L ∈ S)), hf.prodMk (measurable_to_bool ?_), ?_⟩, ⟨?_, fun _ => false, measurable_const,
      ae_of_all _ fun _ => rfl⟩, fun t => ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · refine ((measurable_mk false).comp_aemeasurable ((aem_right h.lab).prodMk ha)).congr (ae_of_all _ fun x => ?_)
      exact (Fin.snoc_last (α := fun _ => Request n) _ _).symm
    · exact (aemeasurable_pi_iff.1 hr.1 j).congr (ae_of_all _ fun x =>
        (Fin.snoc_castSucc (α := fun _ => Request n) _ _ _).symm)
  · convert hS using 1
    ext L; simp
  · filter_upwards [hfe, hSe] with x h1 h2
    exact Prod.ext h1 (decide_eq_decide.2 h2.symm)
  · refine hZ.congr (ae_of_all _ fun x => ?_)
    show (snocRun r l a).Z x = Request.report d.b.U d.z (r.γ x) (List.ofFn (r.s x) ++ [⟨l x, a x, true⟩]) .geometric
    rw [Z_snoc, report_snoc]
    rfl
  · obtain ⟨C, hC, hCe⟩ := h.time t
    refine known_iff.2 ⟨C, hC, ?_⟩
    filter_upwards [hCe, h.full] with x h1 h2
    exact (byTime_iff h2 t).trans (h1.trans (by rw [← now_eq x t true]; rfl))

end IGBlueprint.Lib.N30_4FinJoi
