import IGBlueprint.Lib.N12_2FinLocAux
import IGBlueprint.Lib.N12_2FinSys
import IGBlueprint.Lib.N12_2FinEnt
import IGBlueprint.Lib.N12_2FinSym
import IGBlueprint.Lib.N12_2FinMid

/-!
# Node 12.2: `LocStep`, and the node, from the open steps

`locStep_of_steps`: the localization from `PickStep`, `ViewStep`, `JoinStep`, `FlipTV`, `FreshTV` and `OscStep`.
`n12_2_of_steps`: node 12.2 from these, `BalStep` and 11.4 (`Fact11_4`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {p : Profile}

/-- A weight depends on the output only through its ends. -/
theorem Phi_inv {S : Sys k p} [Nonempty (Copy S.A)] {D : ℝ} {m n I : ℕ} {φ : StripRow → Walks} {Λ : Kernel (Curve × Curve) (ℕ → Output)}
    {H : ℝ} (hH : 0 < H) (h3 : JoinStep)
    (hv : ∀ c d : Tr, Fine c → Fine d → MatT (m + 3) H c d → S.pickV D m c = S.pickV D m d)
    (C : Copy S.A) (y : Pst) (z t : Output) (r : Remainders) (hz : Whole (z, r)) (ht : Whole (t, r)) (he : steO n z = steO n t)
    (hm : MatO H z t) : Phi S D m φ n I Λ C (y, (z, r)) = Phi S D m φ n I Λ C (y, (t, r)) := by
  obtain ⟨a1, a2⟩ := h3 z t r hz ht
  have b1 := a1 n he
  have b2 := a2 H hH hm
  have key : ∀ f, (y, whole (z, r)) = (y, whole (z, r)) → (((y, whole (z, r)), f) ∈ picks S D m φ C ↔ ((y, whole (t, r)), f) ∈ picks S D m φ C) := by
    intro f _
    have e : ∀ hF : Fine (glue φ (y, whole (z, r)) f), Fine (glue φ (y, whole (t, r)) f) → S.pickV D m (glue φ (y, whole (z, r)) f) =
        S.pickV D m (glue φ (y, whole (t, r)) f) := fun hF hF' =>
      hv _ _ hF hF' (glue_mat b2 fun i _ => matO_refl H _)
    constructor
    · rintro ⟨h1, h2⟩
      have h4 := glue_fine hz.1 ht.1 h1 (fine_fut h1)
      exact ⟨h4, (e h1 h4).symm.trans h2⟩
    · rintro ⟨h1, h2⟩
      have h4 := glue_fine ht.1 hz.1 h1 (fine_fut h1)
      exact ⟨h4, (e h4 h1).trans h2⟩
  have e1 : Tp S D m φ n Λ C (y, whole (z, r)) = Tp S D m φ n Λ C (y, whole (t, r)) := by
    show Λ (ste n (whole (z, r)).2) _ = Λ (ste n (whole (t, r)).2) _
    rw [b1]
    congr 1
    exact Set.ext fun f => key f rfl
  show (if idx C ≤ I then _ else _) = (if idx C ≤ I then _ else _)
  rw [e1]

/-- The decision depends on the future only through its ends. -/
theorem ev_inv {S : Sys k p} [Nonempty (Copy S.A)] {D : ℝ} {m I : ℕ} {φ : StripRow → Walks} {H : ℝ} {E : Copy S.A → Set Pst}
    {B : Set (Copy S.A × Update)} (hv : ∀ c d : Tr, Fine c → Fine d → MatT (m + 3) H c d → S.pickV D m c = S.pickV D m d)
    (a : Pst × Output) (f g : ℕ → Output) (hf : ∀ i, FineO (f i)) (hg : ∀ i, FineO (g i)) (h : ∀ i ≤ m + 3, MatO H (f i) (g i)) :
    (a, f) ∈ evB S D m φ I E B ↔ (a, g) ∈ evB S D m φ I E B := by
  have key : ∀ {f g : ℕ → Output}, (∀ i, FineO (g i)) → (Fine (glue φ a f) → Fine (glue φ a g)) := fun hg h1 =>
    glue_fine (fine_now h1) (fine_now h1) h1 hg
  have e : Fine (glue φ a f) → Fine (glue φ a g) → S.pickV D m (glue φ a f) = S.pickV D m (glue φ a g) := fun h1 h2 =>
    hv _ _ h1 h2 (glue_mat (matO_refl H _) h)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨key hg h1, ?_⟩
    show a ∈ pres S D I E B (S.pickV D m (glue φ a g))
    rw [← e h1 (key hg h1)]; exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨key hf h1, ?_⟩
    show a ∈ pres S D I E B (S.pickV D m (glue φ a f))
    rw [e (key hf h1) h1]; exact h2

/-- **`LocStep` from its steps.** -/
theorem locStep_of_steps (hk : ordinary k) (hp : p.valid) (hw : p.one = none) (S : Sys k p) (h1 : PickStep S) (h2 : ViewStep S)
    (h3 : JoinStep) (h4 : FlipTV k p) (h5 : FreshTV k p) (h6 : OscStep S) : LocStep S := by
  intro hne A P hP hac ε hε
  have hPp := hP.1.1
  set δ := ε / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨C₀, c₀, Dr, hC₀, hc₀, hr⟩ := rel_all hk hp hw S
  obtain ⟨I, hI⟩ : ∃ I : ℕ, (2 * C₀) * Real.exp (-(c₀ / 2) * ((I + 1 : ℕ) : ℝ)) ≤ δ := by
    have t : Tendsto (fun n : ℕ => (2 * C₀) * Real.exp (-(c₀ / 2) * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h7 : Tendsto (fun n : ℕ => -(c₀ / 2) * ((n + 1 : ℕ) : ℝ)) atTop atBot :=
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp h7).const_mul (2 * C₀)
    exact (t.eventually (ge_mem_nhds hδ0)).exists
  obtain ⟨m, Dp, hpick⟩ := h1 hne A P hP δ hδ0
  obtain ⟨H₀, hH₀, hflip⟩ := h4 A P hP hac (m + 3) δ hδ0
  obtain ⟨hv, n, hk1⟩ := h2 hne H₀ hH₀
  obtain ⟨Dv, hv⟩ := hv m
  obtain ⟨Dk, hkeep⟩ := hk1 n le_rfl
  obtain ⟨Λ, hΛ, H₁, hH₁, hfresh⟩ := h5 A P hP (m + 3) n δ hδ0
  obtain ⟨H₂, hH₂, Do, hosc⟩ := h6 A P hP n I δ hδ0
  obtain ⟨Dv1, hv1⟩ := (h2 hne H₁ hH₁).1 m
  obtain ⟨Dv2, hv2⟩ := (h2 hne H₂ hH₂).1 m
  obtain ⟨Da, hadm⟩ := adm_ev S
  obtain ⟨Ds, hsel⟩ := selStep hk hp hw S A P hP
  have hev : ∀ᶠ D : ℝ in atTop, (Dr ≤ D ∧ Dp ≤ D ∧ Dv ≤ D ∧ Dk ≤ D) ∧ (Do ≤ D ∧ Dv1 ≤ D ∧ Dv2 ≤ D) ∧ Da ≤ D ∧ Ds ≤ D := by
    refine ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _)))).and
      (((eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _))).and
        ((eventually_ge_atTop _).and (eventually_ge_atTop _)))
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.1 hev
  refine ⟨D₁, fun D hD => ?_⟩
  obtain ⟨⟨d1, d2, d3, d4⟩, ⟨d5, d6, d7⟩, d8, d9⟩ := hD₁ D hD
  have hA := hadm D d8
  have hs := hsel D d9
  have hpf := pick_fit hs
  have hpo := pick_ok hs
  have hrel := fun e => hr D d1 P hP.1 e true
  have ha := data_aem (S := S) (D := D) (fun e => (hrel e).1) hP.2.1
  obtain ⟨φ, mφ, hφ⟩ := walks_ver hk hp hP.1
  have hfine := fine_ae hk hp hw hP.1
  -- the two laws
  have hαp : IsProbabilityMeasure (S.aLaw P D) := (Measure.isProbabilityMeasure_map_iff ha).2 hPp
  have hqf : IsFiniteMeasure (S.qLaw P D) := ⟨(q_mass S hA hk hp hw hP.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 (wt_fin S)))⟩
  have hαq : S.aLaw P D ≪ S.qLaw P D :=
    (Measure.absolutelyContinuous_of_le (dom_of S hA hk hp hw hP ha hpo)).trans (withDensity_absolutelyContinuous _ _)
  set r := (S.aLaw P D).rnDeriv (S.qLaw P D) with hrd
  have hαr : (S.qLaw P D).withDensity r = S.aLaw P D := Measure.withDensity_rnDeriv_eq _ _ hαq
  -- the sets of pasts
  have hE : ∀ C : Copy S.A, ∃ E : Set Pst, MeasurableSet E ∧
      (C.compatible → ((fun X : Chain => X.past 0) ⁻¹' E : Set Chain) =ᵐ[P] S.past D C) := fun C => by
    by_cases hC : C.compatible
    · obtain ⟨E, e1, -, e2⟩ := past_ae S hC hA hk hp hP.1
      exact ⟨E, e1, fun _ => e2⟩
    · exact ⟨∅, .empty, fun h => absurd h hC⟩
  choose E hEm hE using hE
  -- the weights
  obtain ⟨u, W, mu, hu0, mW, hW, hosc⟩ := hosc D d5 (Phi S D m φ n I Λ) (meas_Phi mφ) Phi_le
    (fun C q h => ite_eq_right (not_le.2 h)) (fun C y z t r hz ht => Phi_inv hH₂ h3 (hv2 D d7) C y z t r hz ht)
  have hgood : ∀ᵐ X ∂P, X ∉ {X | ¬ (S.pickV D m (trk k p X) = S.pick D X ∧ S.pickV D m (trk k p X).back = turn (S.pick D X))} →
      S.pickV D m (trk k p X) = S.pick D X ∧ S.pickV D m (trk k p X).back = turn (S.pick D X) :=
    .of_forall fun X hX => not_not.1 hX
  -- the records and the decision with the true future
  have hnf : ∀ B : Set (Copy S.A × Update), MeasurableSet B →
      |(S.aLaw P D).real B - P.real {X | (now k p X, fut k p X) ∈ evB S D m φ I E B}| ≤ 2 * δ := by
    intro B hB
    have e1 : (S.aLaw P D).real B = P.real {X | (S.pick D X, S.obs D (S.pick D X) (Sys.upd k p X)) ∈ B} := by
      unfold Sys.aLaw Measure.real
      rw [Measure.map_apply_of_aemeasurable ha hB]; rfl
    rw [e1]
    refine real_close (N := {X | ¬ (S.pickV D m (trk k p X) = S.pick D X ∧ S.pickV D m (trk k p X).back = turn (S.pick D X))} ∪
      {X | I + 1 ≤ idx (S.pick D X)}) (by positivity) ?_ ?_
    · filter_upwards [hφ, hfine, hpo, ae_all_iff.2 fun C : {C : Copy S.A // C.compatible} => hE C.1 C.2] with X x1 x2 ⟨x3, x4, x5⟩ x6 hX
      rw [mem_union, not_or] at hX
      obtain ⟨g1, -⟩ := not_not.1 hX.1
      have g2 : idx (S.pick D X) ≤ I := Nat.lt_succ_iff.1 (not_le.1 hX.2)
      have g3 : X.past 0 ∈ E (S.pick D X) := (iff_of_eq (x6 ⟨_, x3⟩)).2 x5
      show _ ↔ Fine (glue φ (now k p X) (fut k p X)) ∧ now k p X ∈ pres S D I E B (S.pickV D m (glue φ (now k p X) (fut k p X)))
      rw [glue_eq x1, g1]
      exact ⟨fun h => ⟨x2, ⟨g2, x3⟩, g3, x4, h⟩, fun h => h.2.2.2.2⟩
    · refine (measure_union_le _ _).trans ((add_le_add (hpick D d2) ?_).trans (le_of_eq (?_ : ENNReal.ofReal δ + ENNReal.ofReal δ = _)))
      · have t1 := tail_of hP hC₀ hrel hpf (I + 1)
        have hm : MeasurableSet {z : Copy S.A × Update | I + 1 ≤ idx z.1} :=
          measurable_fst (MeasurableSpace.measurableSet_top (s := {C | I + 1 ≤ idx C}))
        unfold Sys.aLaw at t1
        rw [Measure.map_apply_of_aemeasurable ha hm] at t1
        exact t1.trans (ENNReal.ofReal_le_ofReal hI)
      · rw [← ENNReal.ofReal_add hδ0.le hδ0.le]; congr 1; ring
  -- the weighted records
  have hβ : ∀ B : Set (Copy S.A × Update), MeasurableSet B →
      |(S.aLaw P D).real B - (S.wLaw P D (Phi S D m φ n I Λ)).real B| ≤ 3 * δ := by
    intro B hB
    have b1 := hnf B hB
    have b2 := hfresh H₁ le_rfl (evB S D m φ I E B) (meas_evB mφ hA hEm hB) fun a f g hf hg h => ev_inv (hv1 D d6) a f g hf hg h
    rw [← mix_eq hk hp hP.1 mφ hA hEm hE hB] at b2
    rw [abs_le] at b1 b2 ⊢
    have e2 : (S.wLaw P D (Phi S D m φ n I Λ)).real B = (S.wLaw P D (Phi S D m φ n I Λ) B).toReal := rfl
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have hβf : IsFiniteMeasure (S.wLaw P D (Phi S D m φ n I Λ)) := ⟨by
    rw [mix_eq hk hp hP.1 mφ hA hEm hE .univ]
    refine (lintegral_mono fun X => prob_le_one).trans_lt ?_
    rw [lintegral_one, measure_univ]; exact ENNReal.one_lt_top⟩
  have mk := meas_keep (A := S.A) n
  refine ⟨fun z => u (keep n z), mu.comp mk, fun z => hu0 _, ?_, fun B hB => ?_⟩
  · have c1 : ∫⁻ z, ENNReal.ofReal |(W z).toReal - (r z).toReal| ∂S.qLaw P D ≤ ENNReal.ofReal (2 * (3 * δ)) :=
      dens_close mW (Measure.measurable_rnDeriv _ _) (by rw [← hW]; exact hβf) (by rw [hαr]; infer_instance)
        (fun B hB => by rw [hαr, ← hW]; exact hβ B hB)
    have m1 : Measurable fun z => ENNReal.ofReal |u (keep n z) - (W z).toReal| :=
      ((mu.comp mk).sub mW.ennreal_toReal).abs.ennreal_ofReal
    calc _ ≤ ∫⁻ z, ENNReal.ofReal |u (keep n z) - (W z).toReal| + ENNReal.ofReal |(W z).toReal - (r z).toReal| ∂S.qLaw P D := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
      _ ≤ ENNReal.ofReal δ + ENNReal.ofReal (2 * (3 * δ)) := by rw [lintegral_add_left m1]; exact add_le_add hosc c1
      _ ≤ ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add hδ0.le (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by rw [hδ]; linarith)
  · -- symmetry of the function of the ends
    set v : Copy S.A × Update → ℝ := fun z => u (keep n z) with hvd
    have mv : Measurable v := mu.comp mk
    set Q : Set Tr := {c | Fine c ∧ v (S.pickV D m c, S.obs D (S.pickV D m c) c.row) ∈ B} with hQ
    have mQ : MeasurableSet Q := meas_fine.inter ((mv.comp ((obs_meas S D).comp ((meas_pickV S D m).prodMk meas_row))) hB)
    have inv : ∀ c d, Fine c → Fine d → (c 0).1 = (d 0).1 → MatT (m + 3) H₀ c d → (c ∈ Q ↔ d ∈ Q) := by
      intro c d hc hd h0 hm
      have e1 := hv D d3 c d hc hd hm
      have hm0 := hm 0 (by rw [abs_zero]; exact Int.natCast_nonneg _)
      have hm1 := hm 1 (by rw [abs_one]; push_cast; have : (0 : ℤ) ≤ m := Int.natCast_nonneg m; linarith)
      have e2 := hkeep D d4 (S.pickV D m c) c.row d.row ⟨(hc 0).1, (hc 1).2⟩ ⟨(hd 0).1, (hd 1).2⟩ h0 ⟨hm0.1, hm1.2⟩
      have e3 : v (S.pickV D m c, S.obs D (S.pickV D m c) c.row) = v (S.pickV D m d, S.obs D (S.pickV D m d) d.row) := by
        rw [← e1]; exact congrArg u e2
      show Fine c ∧ _ ↔ Fine d ∧ _
      rw [e3]
      exact ⟨fun h => ⟨hd, h.2⟩, fun h => ⟨hc, h.2⟩⟩
    have b0 := hflip H₀ le_rfl Q mQ inv
    have b1 : |(S.aLaw P D).real (v ⁻¹' B) - P.real {X | trk k p X ∈ Q}| ≤ δ := by
      have e1 : (S.aLaw P D).real (v ⁻¹' B) = P.real {X | v (S.pick D X, S.obs D (S.pick D X) (Sys.upd k p X)) ∈ B} := by
        unfold Sys.aLaw Measure.real
        rw [Measure.map_apply_of_aemeasurable ha (mv hB)]; rfl
      rw [e1]
      refine real_close hδ0.le ?_ (hpick D d2)
      filter_upwards [hgood, hfine] with X x1 x2 hX
      show _ ↔ Fine (trk k p X) ∧ v (S.pickV D m (trk k p X), S.obs D (S.pickV D m (trk k p X)) (Sys.upd k p X)) ∈ B
      rw [(x1 hX).1]
      exact ⟨fun h => ⟨x2, h⟩, fun h => h.2⟩
    have b2 : |(S.aLaw P D).real (S.flip ⁻¹' (v ⁻¹' B)) - P.real {X | (trk k p X).back ∈ Q}| ≤ δ := by
      have e1 : (S.aLaw P D).real (S.flip ⁻¹' (v ⁻¹' B)) =
          P.real {X | v (S.flip (S.pick D X, S.obs D (S.pick D X) (Sys.upd k p X))) ∈ B} := by
        unfold Sys.aLaw Measure.real
        rw [Measure.map_apply_of_aemeasurable ha (meas_flip S (mv hB))]; rfl
      rw [e1]
      refine real_close hδ0.le ?_ (hpick D d2)
      filter_upwards [hgood, hfine] with X x1 x2 hX
      show _ ↔ Fine (trk k p X).back ∧ v (S.pickV D m (trk k p X).back, S.obs D (S.pickV D m (trk k p X).back) (Sys.upd k p X).swap) ∈ B
      rw [(x1 hX).2, obs_turn]
      exact ⟨fun h => ⟨fine_back x2, h⟩, fun h => h.2⟩
    rw [abs_le] at b0 b1 b2 ⊢
    constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2]

/-- **Node 12.2 from the open steps and 11.4.** -/
theorem n12_2_of_steps (h11 : Fact11_4) (h3 : JoinStep)
    (hB : ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none → BalStep k p)
    (h4 : ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none → FlipTV k p)
    (h5 : ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none → FreshTV k p)
    (hS : ∀ (k : ℝ), ordinary k → ∀ (p : Profile), p.valid → p.one = none → ∀ S : Sys k p, PickStep S ∧ ViewStep S ∧ OscStep S) :
    Goal12_2 :=
  goal_of (fun _ hk _ hp hw => sys_of h11 hk hp hw) (fun _ hk _ hp hw => chainStep hk hp hw) nullStep symStep
    fun k hk p hp hw S => ⟨dataStep S hk hp hw (hB k hk p hp hw), domStep hk hp hw S, closeStep S, selStep hk hp hw S,
      locStep_of_steps hk hp hw S (hS k hk p hp hw S).1 (hS k hk p hp hw S).2.1 h3 (h4 k hk p hp hw) (h5 k hk p hp hw)
        (hS k hk p hp hw S).2.2⟩

end IGBlueprint.Lib.N12_2Fin
