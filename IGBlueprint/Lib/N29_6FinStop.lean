import IGBlueprint.S29BanksData
import IGBlueprint.Lib.N26_1FinPas
import IGBlueprint.Lib.N22_1FinExistsExit
import IGBlueprint.Lib.CurvePartClock

/-! Transfer from the plane ray to an exit law. Fresh tips and their banks
only read the past of the ray, with the driver modulo full turns. A property
of this kind passes from the plane ray to the exit law by the comparison of
the stopped rays (`N22_1Fin.existsExit`), once the exit law is unique. The
statement file `S29Banks` is used for its definitions only. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_6Fin
open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin

/-! ### Reading the past only -/

section Congr
variable {e e' : PlaneRay} {T t : ℝ}

theorem freshTip_congr (hη : ∀ u ≤ T, e'.η u = e.η u) (ht : t ≤ T) (h : e'.freshTip t) : e.freshTip t := by
  refine ⟨by rw [←hη t ht]; exact h.1,?_⟩
  rintro ⟨u,hu,he⟩
  exact h.2 ⟨u,hu,by rw [hη u ((le_of_lt hu).trans ht),hη t ht]; exact he⟩

theorem trace_congr (hη : ∀ u ≤ T, e'.η u = e.η u) (ht : t ≤ T) : e'.trace t = e.trace t := by
  unfold PlaneRay.trace
  have h1 : e'.η '' Iic t = e.η '' Iic t := image_congr fun u hu => hη u (le_trans hu ht)
  rw [h1]

theorem portion_congr (hη : ∀ u ≤ T, e'.η u = e.η u) (ht : t ≤ T) {a : ℝ} (ha : a ≤ t) :
    e'.portion a t = e.portion a t := by
  refine N5_2.ofFun_congr fun x hx => ?_
  have h1 : a+(t-a)*x ≤ T := by nlinarith [hx.1,hx.2]
  show pt _ = pt _
  rw [hη _ h1]

theorem prefixTo_congr (hη : ∀ u ≤ T, e'.η u = e.η u) (ht : t ≤ T) : e'.prefixTo t = e.prefixTo t := by
  refine N5_2.ofFun_congr fun x hx => ?_
  have h1 : t+Real.log x ≤ T := by linarith [Real.log_nonpos hx.1 hx.2]
  show (if _ then _ else _) = (if _ then _ else _)
  rw [hη _ h1]

theorem banksAt_congr (hη : ∀ u ≤ T, e'.η u = e.η u) (hX : ∀ u ≤ T, e'.X u = e.X u)
    (hU : ∀ u ≤ T, cis (e'.U u) = cis (e.U u)) (ht : t ≤ T) (h : e.banksAt t) : e'.banksAt t := by
  have hi : e'.inv t = e.inv t := by unfold PlaneRay.inv; rw [trace_congr hη ht]
  have hv : e'.v t = e.v t := by unfold PlaneRay.v PlaneRay.w fracTurn; rw [hU t ht,hX t ht]
  have ho (s : Side) : e'.outerArc t s = e.outerArc t s := by
    unfold PlaneRay.outerArc; rw [hi,hv,hX t ht]
  have hR : {v | v < t ∧ ∃ u < v, e'.η u = e'.η v} = {v | v < t ∧ ∃ u < v, e.η u = e.η v} := by
    ext v
    refine and_congr_right fun hvt => exists_congr fun u => and_congr_right fun huv => ?_
    rw [hη u (by linarith),hη v (by linarith)]
  unfold PlaneRay.banksAt at h ⊢
  dsimp only at h ⊢
  rw [hR,hX t ht]
  refine ⟨h.1,?_⟩
  rcases h.2 with ⟨h1,h2⟩ | ⟨v,u,s,h1,h2,h3,h4,h5⟩
  · exact Or.inl ⟨h1,fun s => by rw [ho,prefixTo_congr hη ht]; exact h2 s⟩
  · have hvt : v < t := h1.1.1
    have hut : u < v := h2.1.1
    have hS : {r | r < v ∧ e'.η r = e'.η v} = {r | r < v ∧ e.η r = e.η v} := by
      ext r
      refine and_congr_right fun hr => ?_
      rw [hη r (by linarith),hη v (by linarith)]
    refine Or.inr ⟨v,u,s,h1,by rw [hS]; exact h2,?_,?_,?_⟩
    · rw [hi,hv,hη u (by linarith)]; exact h3
    · rw [ho,portion_congr hη ht (hut.trans hvt).le]; exact h4
    · rw [ho,portion_congr hη ht hvt.le]; exact h5

end Congr

/-- The property of node 29.6 up to the exit from a window. -/
def BanksTo (V : Window) (e : PlaneRay) : Prop := ∀ t ≤ e.exitTime V, e.freshTip t → e.banksAt t

theorem bare_banks {V : Window} {e : PlaneRay} (hl : Leaves V e) : BanksTo V (bare V e) ↔ BanksTo V e := by
  unfold BanksTo
  rw [bare_exit hl]
  have hU : ∀ u ≤ e.exitTime V, cis ((bare V e).U u) = cis (e.U u) := fun u hu => by
    obtain ⟨n,hn⟩ := exists_turn (e.U (e.exitTime V))
    have h1 : (bare V e).U u = e.U u + (-n : ℤ)*(2*π) := by
      show fracTurn (e.U (e.exitTime V)) + (e.U (min u (e.exitTime V)) - e.U (e.exitTime V)) = _
      rw [min_eq_left hu]
      unfold fullTurn at hn
      push_cast
      linarith
    rw [h1]
    unfold cis
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-n,by push_cast; ring⟩
  have hX : ∀ u ≤ e.exitTime V, (bare V e).X u = e.X u := fun u hu => by
    show e.X (min (e.exitTime V) u) = _
    rw [min_eq_right hu]
  have hη : ∀ u ≤ e.exitTime V, (bare V e).η u = e.η u := fun u hu => by
    show e.η (min (e.exitTime V) u) = _
    rw [min_eq_right hu]
  constructor
  · intro h t ht hf
    exact banksAt_congr (fun u hu => (hη u hu).symm) (fun u hu => (hX u hu).symm) (fun u hu => (hU u hu).symm) ht
      (h t ht (freshTip_congr (fun u hu => (hη u hu).symm) ht hf))
  · intro h t ht hf
    exact banksAt_congr hη hX hU ht (h t ht (freshTip_congr hη ht hf))

/-! ### The comparison of the laws -/

variable {U V : Window} {p : Seed} {m : ℂ → ℝ}

/-- Under uniqueness the stopped exit ray, without its lift, is absolutely
continuous with respect to the stopped plane ray. -/
theorem exit_ac (hp : p.good) (hU : properData U m) (hV : exitWindow V U) (hQ : UniqueExit p U m V) :
    ExitPrescription p m V (exitJoint p m V U) ∧
      (exitJoint p m V U).map (fun x => bare V x.1) ≪ p.rayLaw.map (bare V) := by
  obtain ⟨O,hO,hVO⟩ := exists_outer hU hV
  obtain ⟨J,hJ,hac⟩ := existsExit p hp U m hU V O hV hO hVO
  rw [←eq_exitJoint hQ hJ]
  refine ⟨hJ,?_⟩
  have hent := entrance_fst hp
  have hOU : O ≤ U := subset_closure.trans hO.2.2.2
  have h := hac.map (measurable_snd (α := ModField O p.r) (β := PlaneRay))
  have hgood : ∀ᵐ e ∂p.rayLaw, e ∈ Good := (ae_rayLaw_starts hp).mono fun _ h => h.1.1
  have hm : AEMeasurable (bare V) p.rayLaw := aemeasurable_noLift hgood (aemeasurable_exitTime hgood V)
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (aemeasurable_localRead hOU (ae_good hJ)),
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (aemeasurable_planeRead hp hent)] at h
  have e1 : (entrance p).map (Prod.snd ∘ planeRead p V O) = p.rayLaw.map (bare V) := by
    rw [←hent] at hm ⊢
    rw [AEMeasurable.map_map_of_aemeasurable hm measurable_fst.aemeasurable]; rfl
  rw [e1] at h
  exact h

/-- **Transfer.** A property of the stopped ray which does not read the lift
passes from the plane ray to the exit law. -/
theorem transfer (hp : p.good) (hU : properData U m) (hV : exitWindow V U) (hQ : UniqueExit p U m V)
    {P : PlaneRay → Prop} (hP : ∀ e, Leaves V e → (P (bare V e) ↔ P e)) (h : ∀ᵐ e ∂p.rayLaw, P e) :
    ∀ᵐ x ∂exitJoint p m V U, P x.1 := by
  obtain ⟨hJ,hac⟩ := exit_ac hp hU hV hQ
  have : Fact p.good := ⟨hp⟩
  have hst := ae_rayLaw_starts hp
  have hgood : ∀ᵐ e ∂p.rayLaw, e ∈ Good := hst.mono fun _ h => h.1.1
  have hprob : IsProbabilityMeasure p.rayLaw :=
    (Classical.epsilon_spec (n20_0 p.q p.ρ p.μ hp.1 hp.2).2.2.2.2.1.exists : PlaneLaw p.q p.ρ p.μ p.rayLaw).1
  have hm : AEMeasurable (bare V) p.rayLaw := aemeasurable_noLift hgood (aemeasurable_exitTime hgood V)
  have hq : ∀ᵐ e ∂p.rayLaw, P (bare V e) := by
    filter_upwards [hst,h] with e h1 h2
    exact (hP e (leaves_of hV.1 (Starts.tendsto h1.1) h1.1.1.2.1 (h1.2.2.2 V U hV.2.2))).2 h2
  have himg : ∀ᵐ e ∂p.rayLaw.map (bare V), P e := by
    rw [Measure.map_congr hm.ae_eq_mk]
    refine ae_map_of_ae' hm.measurable_mk (stdAe_ray hgood) (stdAe_ray ?_) ?_
    · refine (ae_map_iff hm.measurable_mk.aemeasurable measurableSet_good).2 ?_
      filter_upwards [hgood,hm.ae_eq_mk] with e h1 h2
      rw [←h2]; exact good_noLift h1 _
    · filter_upwards [hq,hm.ae_eq_mk] with e h1 h2
      rwa [←h2]
  have hmJ : AEMeasurable (fun x : ExitPair U => bare V x.1) (exitJoint p m V U) :=
    (aemeasurable_noLift (ae_ray hJ) (aemeasurable_exitTime (ae_ray hJ) V)).comp_measurable measurable_fst
  filter_upwards [ae_of_ae_map hmJ (hac.ae_le himg),ae_adm hJ] with x h1 h2
  exact (hP x.1 h2.leaves).1 h1

end IGBlueprint.Lib.N29_6Fin
