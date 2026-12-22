import IGBlueprint.Lib.N29_8NameChart
import IGBlueprint.Lib.N29_2TipLogRead
import IGBlueprint.S29Banks
import Batteries.Tactic.OpenPrivate

/-! A measurable reading of the closed chart of the ground-copy lens of a given name, for node
29.8. The rational values of the lifted curve are measurable, a lens of that name is a point of the
Borel candidate set over them, every point of the candidate set is such a lens, and a measurable
selection of the set therefore reads the chart. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open private liftMap_diff chart_eq lens_ends two_banks ae_ground_strip ae_sequence
  sheets_ground_pos physical_nonempty from IGBlueprint.Lib.N29_8NameUnique

namespace IGBlueprint.Lib.N29_8

open IGBlueprint IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace BankDomain :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

local instance : LocallyCompactSpace Dm :=
  (isClosed_closure.isLocallyClosed.inter
    isOpen_compl_singleton.isLocallyClosed).locallyCompactSpace

local instance : LocallyCompactSpace Om :=
  (isOpen_ne_fun continuous_fst continuous_snd : IsOpen {p : Dm × Dm | p.1 ≠ p.2}).locallyCompactSpace

local instance : LocallyCompactSpace H := N1_1.isOpen_H.locallyCompactSpace
local instance : PolishSpace H := N1_1.isOpen_H.polishSpace

local instance : MeasurableSpace C(Dm, ℂ) := borel _
local instance : BorelSpace C(Dm, ℂ) := ⟨rfl⟩
local instance : MeasurableSpace C(Om, ℝ) := borel _
local instance : BorelSpace C(Om, ℝ) := ⟨rfl⟩
local instance : MeasurableSpace C(ℝ, ℂ) := borel _
local instance : BorelSpace C(ℝ, ℂ) := ⟨rfl⟩
local instance : MeasurableSpace C(unitInterval, ℂ) := borel _
local instance : BorelSpace C(unitInterval, ℂ) := ⟨rfl⟩
local instance : MeasurableSpace BankMap := borel _
local instance : BorelSpace BankMap := ⟨rfl⟩

/-! ### The rational values of the lifted curve -/

private lemma exists_fullTurn (x : ℝ) : ∃ n : ℤ, x = fracTurn x + n * fullTurn := by
  have h : Complex.exp ((x : ℂ) * Complex.I) =
      Complex.exp ((fracTurn x : ℂ) * Complex.I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (cis x)
    have h2 : ‖cis x‖ = 1 := by
      unfold cis
      exact Complex.norm_exp_ofReal_mul_I x
    rw [h2, Complex.ofReal_one, one_mul] at h1
    unfold fracTurn
    rw [h1]
    rfl
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa [fullTurn, mul_comm, mul_assoc, mul_left_comm] using this

private lemma fracTurn_shift (x : ℝ) (n : ℤ) : fracTurn (x + n * fullTurn) = fracTurn x := by
  have h : cis (x + n * fullTurn) = cis x := by
    unfold cis fullTurn
    push_cast
    rw [add_mul, Complex.exp_add]
    have e : (n : ℂ) * (2 * (π : ℂ)) * Complex.I = (n : ℂ) * (2 * (π : ℂ) * Complex.I) := by
      ring
    rw [e, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold fracTurn
  rw [h]

private lemma measurable_fracTurn : Measurable fracTurn := by
  unfold fracTurn cis
  exact Complex.measurable_arg.comp (by fun_prop)

/-- The logarithm of the ground copy of a sampled ray, in terms of the ray before the copy was
chosen. -/
private lemma ground_pos {p : Seed} {θ : ℝ} {γ : Ray} {e : PlaneRay} {n : ℤ}
    (he : Lib.N29_1.TipProps e) (hγ : γ = (e.addIndex n).sequence) (t : ℝ) :
    (sheets p θ γ.ground 0).pos t =
      e.tipLog t - ((e.U 0 - fracTurn (e.U 0) : ℝ) : ℂ) * Complex.I := by
  have h1 : (sheets p θ γ.ground 0).pos t =
      deck γ.groundIndex (deck 0 (Ray.logPath ⊤ γ t)) :=
    congrFun (sheets_ground_pos (p := p) (θ := θ) he hγ γ.groundIndex 0).2 t
  have hlive : ∃ m, (0 : ℝ) ≤ Ray.endTime ⊤ γ m := by
    rw [hγ]
    exact Lib.N29_1.live_sequence he n 0
  have hU : (Ray.atClock ⊤ γ 0).U 0 = e.U 0 + n * fullTurn := by
    have hm : (0 : ℝ) ≤ Ray.endTime ⊤ γ (sInf {m | 0 ≤ Ray.endTime ⊤ γ m}) :=
      Nat.sInf_mem (s := {m | (0 : ℝ) ≤ Ray.endTime ⊤ γ m}) hlive
    unfold Ray.atClock
    generalize sInf {m | (0 : ℝ) ≤ Ray.endTime ⊤ γ m} = m at hm ⊢
    rw [hγ, Lib.N29_1.endTime_sequence he] at hm
    rw [hγ]
    show (e.addIndex n).U (min ((e.addIndex n).exitTime (exhauster ⊤ m)) (min 0 0)) = _
    have ht : (e.addIndex n).exitTime (exhauster ⊤ m) = e.exitTime (exhauster ⊤ m) := rfl
    rw [ht, min_self, min_eq_right hm]
    rfl
  have hidx : (Ray.atClock ⊤ γ 0).U 0 = fracTurn ((Ray.atClock ⊤ γ 0).U 0) +
      (Ray.atClock ⊤ γ 0).index 0 * fullTurn :=
    Classical.epsilon_spec (p := fun k : ℤ => (Ray.atClock ⊤ γ 0).U 0 =
      fracTurn ((Ray.atClock ⊤ γ 0).U 0) + k * fullTurn) (exists_fullTurn _)
  rw [hU, fracTurn_shift] at hidx
  have hlog : Ray.logPath ⊤ γ t = deck n (e.tipLog t) := by
    rw [hγ]
    exact Lib.N29_1.logPath_sequence he n t
  have hg : (γ.groundIndex : ℝ) * fullTurn + n * fullTurn = -(e.U 0 - fracTurn (e.U 0)) := by
    unfold Ray.groundIndex
    push_cast
    linear_combination hidx
  have hg' := congrArg (fun r : ℝ => (r : ℂ) * Complex.I) hg
  push_cast at hg'
  rw [h1, hlog]
  simp only [deck]
  push_cast
  linear_combination hg'

variable {Ω : Type} [mΩ : MeasurableSpace Ω]
variable {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
    {γ : Ω → Fin 2 → Ray}

/-- The rational values of the logarithm of the ground copy are measurable. -/
theorem exists_groundCode (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) :
    ∃ y : Ω → ℚ → ℂ, AEMeasurable y P ∧
      ∀ᵐ x ∂P, ∀ q : ℚ, y x q = (sheets p (θ 0) (γ x 0).ground 0).pos q := by
  have hsample := hg.2.2.2.1 0
  obtain ⟨-, -, hs⟩ := hsample
  dsimp only at hs
  rw [ite_eq_left (show (Background.plane p.r).U = ⊤ from rfl)] at hs
  obtain ⟨e, hlaw, hal⟩ := hs
  have he : AEMeasurable e P := measurable_fst.comp_aemeasurable hlaw.1
  have h1 : ∀ᵐ y ∂entrance p, Lib.N29_1.LogProps y.1 :=
    Lib.N29_1.ae_entrance_fst hp (Lib.N29_1.ae_logProps hp hk)
  rw [← hlaw.2] at h1
  have hprops := ae_of_ae_map hlaw.1 h1
  have h2 : ∀ᵐ y ∂entrance p, y.1.generated :=
    Lib.N29_1.ae_entrance_fst hp ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ h => h.1)
  rw [← hlaw.2] at h2
  have hgen := ae_of_ae_map hlaw.1 h2
  have h3 : ∀ᵐ y ∂entrance p, ∀ t : ℝ, y.1.η t ≠ 0 :=
    Lib.N29_1.ae_entrance_fst hp (N23_1.ae_nonzero_rayLaw hp)
  rw [← hlaw.2] at h3
  have hne := ae_of_ae_map hlaw.1 h3
  choose M hM heM using fun q : ℚ => N29_2.exists_measurable_tipLog_at (q : ℝ)
  refine ⟨fun x q => M q (e x) -
      (((e x).U 0 - fracTurn ((e x).U 0) : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · refine aemeasurable_pi_iff.2 fun q => ?_
    have hm : Measurable fun a : PlaneRay =>
        M q a - (((a.U 0 - fracTurn (a.U 0) : ℝ)) : ℂ) * Complex.I := by
      have hu := N24_5.measurable_rayU 0
      exact (hM q).sub ((Complex.measurable_ofReal.comp
        (hu.sub (measurable_fracTurn.comp hu))).mul_const _)
    exact hm.comp_aemeasurable he
  · filter_upwards [hprops, hgen, hne, hal] with x hx hx' hx'' hax q
    obtain ⟨n, -, hn⟩ := hax
    rw [ground_pos hx.toTipProps hn, heM q _ hx' (hx'' _)]

/-! ### Boundary rays and walls -/

private lemma wallPt_inj {x y : ℝ} (h : wallPt x = wallPt y) : x = y := by
  have h' : pt (x : ℂ) = pt (y : ℂ) := congrArg Subtype.val h
  exact Complex.ofReal_injective (OnePoint.coe_injective h')

private lemma wallPt_ne_pInf (x : ℝ) : wallPt x ≠ pInf := fun h =>
  OnePoint.coe_ne_infty (x : ℂ) (congrArg Subtype.val h)

private lemma ne_of_sign {s : Side} {x : ℝ} (h : 0 < s.sign * x) : x ≠ 0 := by
  rintro rfl
  rw [mul_zero] at h
  exact lt_irrefl _ h

private lemma rayK_sub (s : Side) : rayK s ⊆ wallPt '' s.ray ∪ {p0, pInf} := by
  let T : Set ℂ := {z : ℂ | z.im = 0 ∧ 0 ≤ s.sign * z.re}
  have hT : IsClosed T :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))
  have hS : IsClosed (insert pole (pt '' T) : Set Sph) := by
    have hmem : (OnePoint.infty : Sph) ∈ (insert pole (pt '' T) : Set Sph) := mem_insert _ _
    rw [OnePoint.isClosed_iff_of_mem hmem]
    have e : ((↑) : ℂ → Sph) ⁻¹' (insert pole (pt '' T) : Set Sph) = T := by
      ext z
      constructor
      · rintro (h | ⟨w, hw, h⟩)
        · exact absurd h (OnePoint.coe_ne_infty z)
        · exact (OnePoint.coe_injective h : w = z) ▸ hw
      · intro h
        exact mem_insert_of_mem _ (mem_image_of_mem _ h)
    rw [e]
    exact hT
  intro b hb
  have hsub : rayK s ⊆ Subtype.val ⁻¹' (insert pole (pt '' T) : Set Sph) := by
    refine closure_minimal ?_ (hS.preimage continuous_subtype_val)
    rintro _ ⟨x, hx, rfl⟩
    have hx' : 0 < s.sign * x := hx
    exact mem_insert_of_mem _ ⟨(x : ℂ), ⟨by simp, by simpa using hx'.le⟩, rfl⟩
  rcases hsub hb with hb' | ⟨z, ⟨hz1, hz2⟩, hz⟩
  · exact Or.inr (Or.inr (Subtype.ext hb'))
  · have hz' : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hz1])
    have hbz : b = wallPt z.re := by
      refine Subtype.ext ?_
      change b.1 = pt (z.re : ℂ)
      rw [hz']
      exact hz.symm
    rcases hz2.lt_or_eq with h | h
    · exact Or.inl ⟨z.re, h, hbz.symm⟩
    · have h0 : z.re = 0 := by
        have hs : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
        exact (mul_eq_zero.1 h.symm).resolve_left hs
      exact Or.inr (Or.inl (by rw [hbz, h0]; rfl))

/-- A point of a boundary ray lies on the closed arc of the wall. -/
private lemma wall_closure {f : BankMap} {s : Side} {E : ℝ → Sph} {σ τ : ℝ}
    {x : ℝ} (hx : 0 < s.sign * x)
    (hdense : ∀ x : ℚ, 0 < s.sign * x → f (wallPt x) ∈ closure (E '' Ioo σ τ)) :
    f (wallPt x) ∈ closure (E '' Ioo σ τ) := by
  have hopen : IsOpen {y : ℝ | 0 < s.sign * y} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hcl : x ∈ closure ({y : ℝ | 0 < s.sign * y} ∩ range ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.open_subset_closure_inter hopen hx
  have hc : Continuous fun y : ℝ => f (wallPt y) := f.continuous.comp continuous_wallPt
  have h1 := map_mem_closure (t := closure (E '' Ioo σ τ)) hc hcl (by
    rintro y ⟨hy, q, rfl⟩
    exact hdense q hy)
  rwa [closure_closure] at h1

private lemma wall_dense {f : BankMap} {s : Side} {E : ℝ → Sph} {σ τ : ℝ}
    (hE : ContinuousOn E unitInterval) (hw : Wall f s E σ τ) {x : ℝ} (hx : 0 < s.sign * x) :
    f (wallPt x) ∈ closure (E '' Ioo σ τ) := by
  refine wall_closure hx fun q hq => ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨r, hr1, hr2, hr⟩ := hw.2.2.2.2.2.2 q hq n
  exact ⟨E r, mem_image_of_mem _ ⟨hr1, hr2⟩, hr.trans hn⟩

private lemma arc_subset {σ τ : ℝ} (h0 : 0 ≤ σ) (h1 : τ ≤ 1) : Icc σ τ ⊆ unitInterval :=
  fun _ ht => ⟨h0.trans ht.1, ht.2.trans h1⟩

private lemma closure_arc {E : ℝ → Sph} {σ τ : ℝ} (hE : ContinuousOn E unitInterval)
    (h0 : 0 ≤ σ) (h1 : τ ≤ 1) : closure (E '' Ioo σ τ) ⊆ E '' Icc σ τ :=
  closure_minimal (image_mono Ioo_subset_Icc_self)
    (isCompact_Icc.image_of_continuousOn (hE.mono (arc_subset h0 h1))).isClosed

/-- The walls of a candidate are the walls of a lens. -/
private lemma walls_of_wall {v : ℝ → ℂ} (hv : N29_1.ProperLine v) {f : BankMap}
    (hf : Function.Injective f) {s : Side} {σ τ : ℝ} (hw : Wall f s (packedPath v) σ τ) :
    (Curve.ofFun (packedPath v)).precedes (f p0) (f pInf) ∧
      ((Curve.ofFun (packedPath v)).between (f p0) (f pInf)).openTrace = f '' (wallPt '' s.ray) := by
  have hw' := hw
  obtain ⟨h0, h01, h1, e0, e1, hq, -⟩ := hw'
  obtain ⟨hE, hI⟩ := line_facts hv
  have facts := curve_facts hE hI
  have hσ : σ ∈ Icc (0 : ℝ) 1 := ⟨h0, h01.le.trans h1⟩
  have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨h0.trans h01.le, h1⟩
  refine ⟨?_, ?_⟩
  · rw [← e0, ← e1]
    exact (facts.2.2.1 σ hσ τ hτ).2 h01.le
  rw [← e0, ← e1, facts.2.2.2.2 σ hσ τ hτ h01]
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := arc_subset h0 h1 (Ioo_subset_Icc_self ht)
    have hcl : t ∈ closure (Ioo σ τ ∩ range ((↑) : ℚ → ℝ)) :=
      Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo ht
    have hsub : closure (Ioo σ τ ∩ range ((↑) : ℚ → ℝ)) ⊆ Icc σ τ :=
      closure_minimal (inter_subset_left.trans Ioo_subset_Icc_self) isClosed_Icc
    have hmem : packedPath v t ∈ closure (packedPath v '' (Ioo σ τ ∩ range ((↑) : ℚ → ℝ))) :=
      (hE.mono (hsub.trans (arc_subset h0 h1))).image_closure (mem_image_of_mem _ hcl)
    have hK : IsClosed (f '' rayK s) := ((isCompact_rayK s).image f.continuous).isClosed
    have himg : packedPath v '' (Ioo σ τ ∩ range ((↑) : ℚ → ℝ)) ⊆ f '' rayK s := by
      rintro _ ⟨r, ⟨hr, q, rfl⟩, rfl⟩
      exact hq q hr.1 hr.2
    obtain ⟨b, hb, hbt⟩ := closure_minimal himg hK hmem
    rcases rayK_sub s hb with hb' | hb' | hb'
    · exact ⟨b, hb', hbt⟩
    · rw [hb', ← e0] at hbt
      exact absurd (hI hσ htI hbt) ht.1.ne
    · rw [mem_singleton_iff] at hb'
      rw [hb', ← e1] at hbt
      exact absurd (hI hτ htI hbt) ht.2.ne'
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx' : 0 < s.sign * x := hx
    obtain ⟨t, ht, htx⟩ := closure_arc hE h0 h1 (wall_dense hE hw hx')
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, htx⟩
    · rintro rfl
      rw [e0] at htx
      exact ne_of_sign hx' (wallPt_inj (hf htx).symm)
    · rintro rfl
      rw [e1] at htx
      exact wallPt_ne_pInf x (hf htx).symm

/-- The walls of a lens give the wall clause of a candidate. -/
private lemma wall_of_walls {v : ℝ → ℂ} (hv : N29_1.ProperLine v) {f : BankMap}
    (hf : Function.Injective f) {s : Side}
    (hp : (Curve.ofFun (packedPath v)).precedes (f p0) (f pInf))
    (ho : ((Curve.ofFun (packedPath v)).between (f p0) (f pInf)).openTrace =
      f '' (wallPt '' s.ray)) :
    ∃ σ τ, Wall f s (packedPath v) σ τ := by
  obtain ⟨hE, hI⟩ := line_facts hv
  have facts := curve_facts hE hI
  have hx := hp.1
  have hy := hp.2.1
  rw [facts.2.1] at hx hy
  obtain ⟨σ, hσ, e0⟩ := hx
  obtain ⟨τ, hτ, e1⟩ := hy
  have hle : σ ≤ τ := by
    rw [← e0, ← e1] at hp
    exact (facts.2.2.1 σ hσ τ hτ).1 hp
  have hlt : σ < τ := by
    refine lt_of_le_of_ne hle fun h => ?_
    rw [h, e1] at e0
    exact wallPt_ne_pInf 0 (hf e0).symm
  rw [← e0, ← e1, facts.2.2.2.2 σ hσ τ hτ hlt] at ho
  refine ⟨σ, τ, hσ.1, hlt, hτ.2, e0, e1, fun q hq1 hq2 => ?_, fun x hx n => ?_⟩
  · have h : packedPath v q ∈ f '' (wallPt '' s.ray) := ho ▸ mem_image_of_mem _ ⟨hq1, hq2⟩
    exact image_mono subset_closure h
  · have h : f (wallPt x) ∈ packedPath v '' Ioo σ τ :=
      ho.symm ▸ mem_image_of_mem _ (mem_image_of_mem _ (show (x : ℝ) ∈ s.ray from hx))
    obtain ⟨t, ht, htx⟩ := h
    have hsub : Ioo σ τ ⊆ unitInterval := Ioo_subset_Icc_self.trans (arc_subset hσ.1 hτ.2)
    have hO : IsOpen (Ioo σ τ ∩ packedPath v ⁻¹'
        Metric.ball (f (wallPt x)) (1 / ((n : ℝ) + 1))) :=
      (hE.mono hsub).isOpen_inter_preimage isOpen_Ioo Metric.isOpen_ball
    have hne : (Ioo σ τ ∩ packedPath v ⁻¹'
        Metric.ball (f (wallPt x)) (1 / ((n : ℝ) + 1))).Nonempty := by
      refine ⟨t, ht, ?_⟩
      show packedPath v t ∈ Metric.ball (f (wallPt x)) _
      rw [htx]
      exact Metric.mem_ball_self (by positivity)
    obtain ⟨q, hq, hd⟩ := Rat.denseRange_cast.exists_mem_open hO hne
    refine ⟨q, hq.1, hq.2, ?_⟩
    rw [dist_comm]
    exact hd

/-! ### A lens of the name is a point of the candidate set -/

private lemma line_bound {v : ℝ → ℂ} (hv : N29_1.ProperLine v) :
    ∃ M : ℝ, ∀ t, (v t).re = 0 → |(v t).im| ≤ M := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (hv.lo.eventually (eventually_lt_atBot (0 : ℝ)))
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hv.hi.eventually (eventually_gt_atTop (0 : ℝ)))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (Complex.continuous_im.comp hv.cont).continuousOn
  refine ⟨M, fun t ht => ?_⟩
  have h1 : a ≤ t := by
    by_contra h
    have := ha t (le_of_not_ge h)
    simp only [Function.comp_apply, ht] at this
    exact lt_irrefl _ this
  have h2 : t ≤ b := by
    by_contra h
    have := hb t (le_of_not_ge h)
    simp only [Function.comp_apply, ht] at this
    exact lt_irrefl _ this
  exact hM t ⟨h1, h2⟩

/-- A path from a point of the far component to a far point of the imaginary axis. -/
private lemma far_path {R : Set ℂ} (hR : IsClosed R) {z : ℂ} {l : Filter ℝ} [l.NeBot]
    (hz : ∀ᶠ y : ℝ in l, z ∈ connectedComponentIn Rᶜ (y * Complex.I))
    {S : Set ℝ} (hS : S.OrdConnected) (hSl : ∀ᶠ y in l, y ∈ S)
    (hoff : ∀ y ∈ S, (y : ℂ) * Complex.I ∉ R) {N : ℝ} (hN : N ∈ S) :
    ∃ u : C(unitInterval, ℂ), u 0 = z ∧ u 1 = N * Complex.I ∧ ∀ s, u s ∉ R := by
  obtain ⟨y, hy, hyS⟩ := (hz.and hSl).exists
  have hseg : IsPreconnected ((fun r : ℝ => (r : ℂ) * Complex.I) '' S) :=
    hS.isPreconnected.image _ (by fun_prop : Continuous fun r : ℝ => (r : ℂ) * Complex.I).continuousOn
  have hsub : (fun r : ℝ => (r : ℂ) * Complex.I) '' S ⊆ Rᶜ := by
    rintro _ ⟨r, hr, rfl⟩
    exact hoff r hr
  have hcomp : (y : ℂ) * Complex.I ∈ connectedComponentIn Rᶜ ((N : ℂ) * Complex.I) :=
    hseg.subset_connectedComponentIn (mem_image_of_mem _ hN) hsub (mem_image_of_mem _ hyS)
  have hzc : z ∈ connectedComponentIn Rᶜ ((N : ℂ) * Complex.I) := by
    rw [connectedComponentIn_eq hcomp]
    exact hy
  have hNc : (N : ℂ) * Complex.I ∈ connectedComponentIn Rᶜ ((N : ℂ) * Complex.I) :=
    mem_connectedComponentIn (hoff N hN)
  have hpc : IsPathConnected (connectedComponentIn Rᶜ ((N : ℂ) * Complex.I)) :=
    (hR.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected).1
      ⟨⟨_, hNc⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨g, hg⟩ := hpc.joinedIn z hzc _ hNc
  exact ⟨⟨g, g.continuous⟩, g.source, g.target,
    fun s => connectedComponentIn_subset _ _ (hg s)⟩

private lemma line_isClosed {v : ℝ → ℂ} (hv : N29_1.ProperLine v) : IsClosed (range v) := by
  refine (isProperMap_iff_tendsto_cocompact.2 ⟨hv.cont, ?_⟩).isClosedMap.isClosed_range
  rw [cocompact_eq_atBot_atTop, tendsto_sup, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded, ← tendsto_norm_atTop_iff_cobounded]
  constructor
  · refine tendsto_atTop_mono (fun t => Complex.abs_re_le_norm (v t)) ?_
    exact tendsto_abs_atBot_atTop.comp hv.lo
  · refine tendsto_atTop_mono (fun t => Complex.abs_re_le_norm (v t)) ?_
    exact tendsto_abs_atTop_atTop.comp hv.hi

private lemma exists_cand {a b c : Passage} (hs : StripData a b c) {l : Lens}
    (hl : l.incident a c) (hsc : l.scaled) {i : ℕ}
    (hi : sInf {j | planeList j ∈ l.physical} = i) {y : ℚ → ℂ}
    (hy : ∀ q : ℚ, y q = a.pos (q : ℝ)) : ∃ r : Raw, Cand i y (mk r) := by
  have ha := properLine_of_line hs.1
  have hc := properLine_of_line hs.2.2.1
  have hlv := hl.1
  have hlv' := hlv
  obtain ⟨⟨-, -, hb0, -, -⟩, hmaps, hcont, hbij, hpair⟩ := hlv'
  have hLd := liftMap_diff hlv
  have hwalls := hl.2.2
  have hD : ∀ z : Dm, pt (z : ℂ) ∈ closure half := fun z => (bd z).2
  let f : BankMap := ⟨fun b => l.chart b.1, continuousOn_iff_continuous_domRestrict.1 hcont⟩
  have hf : Function.Injective f := fun b b' h => Subtype.ext (hbij.injOn b.2 b'.2 h)
  have hentry : l.entry = f p0 := rfl
  have hexit : l.exit = f pInf := rfl
  have hbank : ∀ s : Side, bank l.chart s = f '' (wallPt '' s.ray) := by
    intro s
    unfold bank Side.physicalRay
    rw [image_image, image_image]
    rfl
  -- the two walls
  have hpr : (Curve.ofFun (packedPath a.pos)).precedes (f p0) (f pInf) := by
    have h := hwalls.1
    rwa [packedLine_eq] at h
  have hpl : (Curve.ofFun (packedPath c.pos)).precedes (f p0) (f pInf) := by
    have h := hwalls.2.1
    rwa [packedLine_eq] at h
  have hor : ((Curve.ofFun (packedPath a.pos)).between (f p0) (f pInf)).openTrace =
      f '' (wallPt '' Side.right.ray) := by
    have h := hwalls.2.2.1
    rwa [packedLine_eq, hbank] at h
  have hol : ((Curve.ofFun (packedPath c.pos)).between (f p0) (f pInf)).openTrace =
      f '' (wallPt '' Side.left.ray) := by
    have h := hwalls.2.2.2
    rwa [packedLine_eq, hbank] at h
  obtain ⟨σ1, τ1, hR⟩ := wall_of_walls ha hf hpr hor
  obtain ⟨σ2, τ2, hL⟩ := wall_of_walls hc hf hpl hol
  -- the finite values of the chart
  have hrange : ∀ z : Dm, l.chart (pt (z : ℂ)) ∈ range packed := by
    intro z
    by_cases hz : 0 < (z : ℂ).im
    · have hzH : (z : ℂ) ∈ H := hz
      obtain ⟨w, -, hw⟩ := hmaps (mem_image_of_mem pt hzH)
      exact ⟨w, hw⟩
    · have him : (z : ℂ).im = 0 := by
        have h : (z : ℂ) ∈ closure {u : ℂ | 0 < u.im} := z.2.1
        rw [Complex.closure_setOfPred_lt_im] at h
        exact le_antisymm (not_lt.1 hz) h
      have hzr : ((z : ℂ).re : ℂ) = z := Complex.ext (by simp) (by simp [him])
      have hre : (z : ℂ).re ≠ 0 := by
        intro h
        rw [h, Complex.ofReal_zero] at hzr
        exact z.2.2 hzr.symm
      have key : ∀ (s : Side) (v : ℝ → ℂ), N29_1.ProperLine v →
          ∀ σ τ, Wall f s (packedPath v) σ τ → 0 < s.sign * (z : ℂ).re →
          l.chart (pt (z : ℂ)) ∈ range packed := by
        intro s v hv σ τ hw hsx
        have h := (walls_of_wall hv hf hw).2
        have facts := curve_facts (line_facts hv).1 (line_facts hv).2
        have hw' := hw
        obtain ⟨h0, h01, h1, e0, e1, -, -⟩ := hw'
        rw [← e0, ← e1, facts.2.2.2.2 σ ⟨h0, h01.le.trans h1⟩ τ ⟨h0.trans h01.le, h1⟩ h01] at h
        have hmem : f (wallPt (z : ℂ).re) ∈ packedPath v '' Ioo σ τ :=
          h.symm ▸ mem_image_of_mem _ (mem_image_of_mem _ (show (z : ℂ).re ∈ s.ray from hsx))
        obtain ⟨t, ht, htx⟩ := hmem
        have ht0 : 0 < t := h0.trans_lt ht.1
        have ht1 : t < 1 := ht.2.trans_le h1
        refine ⟨v (logit t), ?_⟩
        have e : l.chart (pt (z : ℂ)) = f (wallPt (z : ℂ).re) := by
          show l.chart (pt (z : ℂ)) = l.chart (pt (((z : ℂ).re : ℝ) : ℂ))
          rw [hzr]
        rw [e, ← htx, packed_eq]
        unfold packedPath phi
        rw [ite_eq_right (not_le.2 ht0), ite_eq_right (not_le.2 ht1)]
      rcases lt_or_gt_of_ne hre with h | h
      · exact key .left c.pos hc σ2 τ2 hL (by simpa [Side.sign] using h)
      · exact key .right a.pos ha σ1 τ1 hR (by simpa [Side.sign] using h)
  have hpk : ∀ z : Dm, l.chart (pt (z : ℂ)) = packed (l.liftMap z) := by
    intro z
    obtain ⟨w, hw⟩ := hrange z
    have e : l.liftMap z = w := by
      show unpack (l.chart (pt (z : ℂ))) = w
      rw [← hw, unpack_packed]
    rw [e, hw]
  -- the lift on the punctured closed half plane
  have hLc : Continuous fun z : Dm => l.liftMap z := by
    have hg : Continuous fun z : Dm => pt (dia (l.liftMap z)) := by
      have e : (fun z : Dm => pt (dia (l.liftMap z))) = fun z => f (bd z) := by
        funext z
        rw [← packed_eq, ← hpk]
        rfl
      rw [e]
      exact f.continuous.comp continuous_bd
    have hd : Continuous fun z : Dm => dia (l.liftMap z) :=
      (OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff).2 hg
    have h := continuousOn_diaInv.comp_continuous hd fun z => dia_mem _
    exact h.congr fun z => diaInv_dia _
  let L : C(Dm, ℂ) := ⟨fun z => l.liftMap z, hLc⟩
  have hTc : Continuous fun q : Om => l.turn q.1.1 q.1.2 := by
    have h := hpair.1
    refine h.comp_continuous (f := fun q : Om => ((q.1.1 : ℂ), (q.1.2 : ℂ))) (by fun_prop)
      fun q => ?_
    exact ⟨q.1.1.2, q.1.2.2, fun e => q.2 (Subtype.ext e)⟩
  let T : C(Om, ℝ) := ⟨fun q => l.turn q.1.1 q.1.2, hTc⟩
  -- the mark
  have hmark : ∃ z ∈ H, ‖z‖ = 1 ∧ l.project z = planeList i := by
    have h := hsc
    unfold Lens.scaled at h
    dsimp only at h
    rwa [hi] at h
  obtain ⟨zm, hzm, hnm, hpm⟩ := hmark
  let mark : H := ⟨zm, hzm⟩
  have hgap : points l.dom ⊆ a.gapRegion c := by
    obtain ⟨w, -, e⟩ := hl.2.1
    rw [e]
    exact connectedComponentIn_subset _ _
  have hzdom : l.liftMap zm ∈ points l.dom := hLd.2.2.1 hzm
  -- the height
  obtain ⟨M, hM⟩ := line_bound ha
  obtain ⟨N, hN⟩ := exists_nat_gt (M + 2 * π)
  have hπ := Real.pi_pos
  have hcpos : c.pos = deck 1 ∘ a.pos := hs.2.2.2.1
  have hcre : ∀ t, (c.pos t).re = (a.pos t).re := by
    intro t
    simp [hcpos, deck, fullTurn]
  have hcim : ∀ t, (c.pos t).im = (a.pos t).im + 2 * π := by
    intro t
    simp [hcpos, deck, fullTurn]
  have hup : ∀ t, ∀ r : ℝ, (N : ℝ) ≤ r → a.pos t ≠ r * Complex.I := by
    intro t r hr h
    have hre : (a.pos t).re = 0 := by rw [h]; simp
    have him : (a.pos t).im = r := by rw [h]; simp
    have := (le_abs_self _).trans (hM t hre)
    linarith
  have hdown : ∀ t, ∀ r : ℝ, r ≤ -(N : ℝ) → c.pos t ≠ r * Complex.I := by
    intro t r hr h
    have hre : (a.pos t).re = 0 := by rw [← hcre, h]; simp
    have him : (a.pos t).im + 2 * π = r := by rw [← hcim, h]; simp
    have := (neg_le_abs _).trans (hM t hre)
    linarith
  obtain ⟨up, up0, up1, upoff⟩ := far_path (line_isClosed ha) (z := l.liftMap zm) (l := atTop)
    (hgap hzdom).1 (S := Ici (N : ℝ)) ordConnected_Ici (Ici_mem_atTop _)
    (by rintro r hr ⟨t, ht⟩; exact hup t r hr ht) (N := (N : ℝ)) self_mem_Ici
  obtain ⟨down, down0, down1, downoff⟩ := far_path (line_isClosed hc) (z := l.liftMap zm)
    (l := atBot) (hgap hzdom).2 (S := Iic (-(N : ℝ))) ordConnected_Iic (Iic_mem_atBot _)
    (by rintro r hr ⟨t, ht⟩; exact hdown t r hr ht) (N := -(N : ℝ)) self_mem_Iic
  let v : C(ℝ, ℂ) := ⟨a.pos, ha.cont⟩
  have hturn : (turnUp v : ℝ → ℂ) = c.pos := by
    funext t
    rw [hcpos]
    show a.pos t + ((2 * π : ℝ) : ℂ) * Complex.I = deck 1 (a.pos t)
    simp [deck, fullTurn]
  refine ⟨(v, f, L, T, ((σ1, τ1), (σ2, τ2)), mark, N, up, down), ?_⟩
  refine
    { code := fun q => (hy q).symm
      inj := hf
      hol := ?_
      val := fun z => hpk z
      turn := fun q => ?_
      symm := fun q => ?_
      right := hR
      left := by
        change Wall f .left (packedPath (turnUp v)) σ2 τ2
        rw [hturn]
        exact hL
      mark_norm := hnm
      mark_val := hpm
      first := fun j hj z h => ?_
      off := fun z t h => ?_
      off' := fun z t h => ?_
      ray_up := hup
      ray_down := fun t r hr => ?_
      up0 := up0
      up1 := by
        change up 1 = ((N : ℝ) : ℂ) * Complex.I
        exact up1
      up_off := fun s t h => upoff s ⟨t, h.symm⟩
      down0 := down0
      down1 := down1
      down_off := fun s t h => downoff s ⟨t, ?_⟩ }
  · refine hLd.1.congr fun z hz => ?_
    show upperVal (L.comp ⟨inD, continuous_inD⟩) z = l.liftMap z
    unfold upperVal
    rw [dite_eq_left hz]
    rfl
  · have h := hpair.2 q.1.1 q.1.1.2 q.1.2 q.1.2.2 fun e => q.2 (Subtype.ext e)
    exact h.1.2
  · exact (hpair.2 q.1.1 q.1.1.2 q.1.2 q.1.2.2 fun e => q.2 (Subtype.ext e)).2
  · have hmem : planeList j ∈ l.physical := ⟨l.liftMap z, hLd.2.2.1 z.2, h⟩
    have : i ≤ j := hi ▸ Nat.sInf_le hmem
    exact absurd hj (not_lt.2 this)
  · have h1 := connectedComponentIn_subset _ _ ((hgap (hLd.2.2.1 z.2)).1.exists.choose_spec)
    exact h1 ⟨t, h.symm⟩
  · have h1 := connectedComponentIn_subset _ _ ((hgap (hLd.2.2.1 z.2)).2.exists.choose_spec)
    refine h1 ⟨t, ?_⟩
    rw [← hturn]
    exact h.symm
  · change turnUp v t ≠ r * Complex.I
    rw [hturn]
    exact hdown t r hr
  · rw [← hturn]
    exact h.symm

/-! ### A point of the candidate set is a lens of the name -/

private lemma not_packed_line {v : ℝ → ℂ} {z : ℂ} {t : ℝ} (h : packedPath v t = packed z) :
    z ∈ range v := by
  rw [packed_eq] at h
  have h' : phi v t = dia z := OnePoint.coe_injective h
  have hz := dia_mem z
  unfold phi at h'
  split_ifs at h'
  · rw [← h'] at hz
    exact absurd hz (by simp [diamond])
  · rw [← h'] at hz
    exact absurd hz (by simp [diamond])
  · have e := congrArg diaInv h'
    rw [diaInv_dia, diaInv_dia] at e
    exact ⟨_, e⟩

private lemma cand_unique {a b c : Passage} (hs : StripData a b c) {l : Lens}
    (hl : l.incident a c) (hsc : l.scaled) {i : ℕ}
    (hi : sInf {j | planeList j ∈ l.physical} = i)
    (hne : {j | planeList j ∈ l.physical}.Nonempty) {y : ℚ → ℂ}
    (hy : ∀ q : ℚ, y q = a.pos (q : ℝ)) {w : Wit} (hw : Cand i y w) :
    EqOn (fillChart w.f) l.chart (closure half) := by
  have ha := properLine_of_line hs.1
  have hc := properLine_of_line hs.2.2.1
  have hva : (w.v : ℝ → ℂ) = a.pos :=
    Rat.denseRange_cast.equalizer w.v.continuous ha.cont
      (funext fun q => (hw.code q).trans (hy q))
  have hcpos : c.pos = deck 1 ∘ a.pos := hs.2.2.2.1
  have hvc : (turnUp w.v : ℝ → ℂ) = c.pos := by
    funext t
    rw [hcpos]
    show w.v t + ((2 * π : ℝ) : ℂ) * Complex.I = deck 1 (a.pos t)
    rw [congrFun hva t]
    simp [deck, fullTurn]
  have hR : Wall w.f .right (packedPath a.pos) w.walls.1.1 w.walls.1.2 := hva ▸ hw.right
  have hL : Wall w.f .left (packedPath c.pos) w.walls.2.1 w.walls.2.2 := hvc ▸ hw.left
  let L : ℂ → ℂ := fun z => if h : z ∈ closure H \ {0} then w.L ⟨z, h⟩ else 0
  have hLD : ∀ z : Dm, L z = w.L z := fun z => dite_eq_left z.2
  have hLH : ∀ z : H, L z = w.L (inD z) := fun z => hLD (inD z)
  have hHD : ∀ z ∈ H, z ∈ closure H \ {0} := fun z hz => (inD ⟨z, hz⟩).2
  let g : SphereMap := fillChart w.f
  have hg : ∀ z : Dm, g (pt (z : ℂ)) = packed (w.L z) := fun z =>
    (fill_at w.f (bd z).2).trans (hw.val z)
  have hgH : ∀ z ∈ H, g (pt z) = packed (L z) := fun z hz => by
    rw [hg ⟨z, hHD z hz⟩, ← hLD]
  have hLinj : ∀ z z' : Dm, w.L z = w.L z' → z = z' := by
    intro z z' h
    have h1 : w.f (bd z) = w.f (bd z') := by rw [hw.val, hw.val, h]
    have h2 := congrArg Subtype.val (hw.inj h1)
    exact Subtype.ext (OnePoint.coe_injective h2)
  have hLinjH : InjOn L H := by
    intro z hz z' hz' h
    have h' : w.L ⟨z, hHD z hz⟩ = w.L ⟨z', hHD z' hz'⟩ := by
      rw [← hLD, ← hLD]
      exact h
    exact congrArg Subtype.val (hLinj _ _ h')
  have hLd : DifferentiableOn ℂ L H := by
    refine hw.hol.congr fun z hz => ?_
    unfold upperVal
    rw [dite_eq_left hz]
    exact hLH ⟨z, hz⟩
  have hHo : IsOpen H := N1_1.isOpen_H
  have hHc : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  let V : Set ℂ := L '' H
  have hVo : IsOpen V := by
    rcases (hLd.analyticOnNhd hHo).is_constant_or_isOpen hHc with ⟨k, hk⟩ | hop
    · have hI1 : Complex.I ∈ H := by
        show 0 < Complex.I.im
        simp
      have hI2 : 2 * Complex.I ∈ H := by
        show 0 < (2 * Complex.I).im
        simp
      have h := hLinjH hI1 hI2 ((hk _ hI1).trans (hk _ hI2).symm)
      have := congrArg Complex.im h
      simp at this
    · exact hop H Subset.rfl hHo
  have hVc : IsPreconnected V := hHc.image L hLd.continuousOn
  have hVne : V.Nonempty := ⟨L w.mark, mem_image_of_mem _ w.mark.2⟩
  let T : ℂ → ℂ → ℝ := fun z z' =>
    if h : z ∈ closure H \ {0} ∧ z' ∈ closure H \ {0} ∧ z ≠ z' then
      w.T ⟨(⟨z, h.1⟩, ⟨z', h.2.1⟩), fun e => h.2.2 (congrArg Subtype.val e)⟩
    else 0
  let m : Lens := ⟨⟨V, hVo⟩, g, T⟩
  have hmV : points m.dom = V := rfl
  have hmlift : ∀ z : Dm, m.liftMap z = w.L z := by
    intro z
    show unpack (g (pt (z : ℂ))) = w.L z
    rw [hg, unpack_packed]
  have hmliftH : ∀ z ∈ H, m.liftMap z = L z := fun z hz => by
    rw [hmlift ⟨z, hHD z hz⟩, ← hLD]
  -- the chart of the candidate lens
  have hF : ∀ z ∈ H, (pt ∘ unpack ∘ g) (pt z) = pt (L z) := by
    intro z hz
    show pt (unpack (g (pt z))) = pt (L z)
    rw [hgH z hz, unpack_packed]
  have hptV : onSphere m.dom = pt '' V := rfl
  have hhalf : half = pt '' H := rfl
  have hbij0 : BijOn (pt ∘ unpack ∘ g) half (onSphere m.dom) := by
    rw [hptV, hhalf]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [hF z hz]
      exact mem_image_of_mem _ (mem_image_of_mem _ hz)
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ h
      rw [hF z hz, hF z' hz'] at h
      rw [hLinjH hz hz' (OnePoint.coe_injective h)]
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨pt z, mem_image_of_mem _ hz, hF z hz⟩
  have hnear : ∀ z ∈ H, (pt ∘ unpack ∘ g) ∘ pt =ᶠ[𝓝 z] fun u => pt (L u) := fun z hz => by
    filter_upwards [hHo.mem_nhds hz] with u hu
    exact hF u hu
  have hunif : IsUniformization (pt ∘ unpack ∘ g) half (onSphere m.dom) := by
    refine ⟨⟨N1_1.isOpen_half, ?_⟩, ⟨?_, ?_⟩, hbij0, ?_, ?_⟩
    · rw [hhalf]
      exact ⟨⟨pt w.mark, mem_image_of_mem _ w.mark.2⟩,
        hHc.image _ OnePoint.continuous_coe.continuousOn⟩
    · rw [hptV]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hVo
    · rw [hptV]
      exact ⟨hVne.image _, hVc.image _ OnePoint.continuous_coe.continuousOn⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 ?_
      refine (ContinuousAt.congr ?_ (hnear z hz).symm)
      exact OnePoint.continuous_coe.continuousAt.comp
        (hLd.differentiableAt (hHo.mem_nhds hz)).continuousAt
    · rintro z ⟨u, hu, e⟩ -
      obtain rfl : u = z := OnePoint.coe_injective e
      refine (hLd.differentiableAt (hHo.mem_nhds hu)).congr_of_eventuallyEq ?_
      filter_upwards [hHo.mem_nhds hu] with x hx
      show value ((pt ∘ unpack ∘ g) (pt x)) = L x
      rw [hF x hx]
      rfl
  have hroom : m.room = packed '' V := rfl
  have himage : g '' half = packed '' V := by
    rw [hhalf, image_image]
    show (fun z => g (pt z)) '' H = packed '' (L '' H)
    rw [image_image]
    exact image_congr hgH
  have hgc : ContinuousOn g (closure half) := fill_cont w.f
  have himage' : g '' closure half = closure (packed '' V) := by
    refine Subset.antisymm ?_ ?_
    · rw [← himage]
      exact hgc.image_closure
    · rw [← himage]
      exact closure_minimal (image_mono subset_closure)
        (isClosed_closure.isCompact.image_of_continuousOn hgc).isClosed
  have hmvalid : m.valid := by
    refine ⟨hunif, ?_, hgc, ⟨?_, fill_inj hw.inj, ?_⟩, ?_, ?_⟩
    · rintro x hx
      change g x ∈ packed '' V
      rw [← himage]
      exact mem_image_of_mem _ hx
    · intro x hx
      change g x ∈ closure (packed '' V)
      rw [← himage']
      exact mem_image_of_mem _ hx
    · change SurjOn g (closure half) (closure (packed '' V))
      rw [← himage']
      exact surjOn_image _ _
    · have h1 : ContinuousOn (Function.uncurry T)
          {z : ℂ × ℂ | z.1 ∈ closure H \ {0} ∧ z.2 ∈ closure H \ {0} ∧ z.1 ≠ z.2} := by
        rw [continuousOn_iff_continuous_domRestrict]
        have e : ({z : ℂ × ℂ | z.1 ∈ closure H \ {0} ∧ z.2 ∈ closure H \ {0} ∧
              z.1 ≠ z.2}).domRestrict (Function.uncurry T) =
            fun z => w.T ⟨(⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2.1⟩),
              fun e => z.2.2.2 (congrArg Subtype.val e)⟩ := by
          funext z
          exact dite_eq_left z.2
        rw [e]
        refine w.T.continuous.comp ?_
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
        · exact (continuous_snd.comp continuous_subtype_val).subtype_mk _
      exact h1
    · intro z hz z' hz' hzz
      have hT : T z z' = w.T ⟨(⟨z, hz⟩, ⟨z', hz'⟩), fun e => hzz (congrArg Subtype.val e)⟩ :=
        dite_eq_left ⟨hz, hz', hzz⟩
      have hT' : T z' z = w.T ⟨(⟨z', hz'⟩, ⟨z, hz⟩),
          fun e => hzz (congrArg Subtype.val e).symm⟩ :=
        dite_eq_left ⟨hz', hz, hzz.symm⟩
      change ArgOf (T z z') ((m.liftMap z' - m.liftMap z) / (z' - z)) ∧ T z z' = T z' z
      rw [hmlift ⟨z, hz⟩, hmlift ⟨z', hz'⟩, hT, hT']
      refine ⟨⟨?_, hw.turn ⟨(⟨z, hz⟩, ⟨z', hz'⟩), fun e => hzz (congrArg Subtype.val e)⟩⟩,
        hw.symm ⟨(⟨z, hz⟩, ⟨z', hz'⟩), fun e => hzz (congrArg Subtype.val e)⟩⟩
      refine div_ne_zero (sub_ne_zero.2 fun h => hzz ?_) (sub_ne_zero.2 hzz.symm)
      exact congrArg Subtype.val (hLinj _ _ h).symm
  -- the domain is a component of the gap
  let z1 := L w.mark
  have hz1 : z1 ∈ V := mem_image_of_mem _ w.mark.2
  have hz1w : z1 = w.L (inD w.mark) := hLH w.mark
  have hoffa : V ⊆ (range a.pos)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨t, ht⟩
    exact hw.off ⟨z, hz⟩ t (by rw [← hLH, congrFun hva t]; exact ht.symm)
  have hoffc : V ⊆ (range c.pos)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨t, ht⟩
    exact hw.off' ⟨z, hz⟩ t (by rw [← hLH, congrFun hvc t]; exact ht.symm)
  have hfar : ∀ {R : Set ℂ}, V ⊆ Rᶜ → ∀ {l : Filter ℝ} {S : Set ℝ}, S.OrdConnected →
      (∀ᶠ y in l, y ∈ S) → (∀ y ∈ S, (y : ℂ) * Complex.I ∉ R) → ∀ N ∈ S,
      ∀ u : C(unitInterval, ℂ), u 0 = z1 → u 1 = N * Complex.I → (∀ s, u s ∉ R) →
      ∀ z ∈ V, ∀ᶠ y : ℝ in l, z ∈ connectedComponentIn Rᶜ (y * Complex.I) := by
    intro R hVR l S hS hSl hoff N hN u u0 u1 hu z hz
    have hpath : (N : ℂ) * Complex.I ∈ connectedComponentIn Rᶜ z1 := by
      refine (isPreconnected_range u.continuous).subset_connectedComponentIn ⟨0, u0⟩ ?_ ⟨1, u1⟩
      rintro _ ⟨s, rfl⟩
      exact hu s
    have hzc : z ∈ connectedComponentIn Rᶜ z1 :=
      hVc.subset_connectedComponentIn hz1 hVR hz
    filter_upwards [hSl] with y hy
    have hseg : IsPreconnected ((fun r : ℝ => (r : ℂ) * Complex.I) '' S) :=
      hS.isPreconnected.image _
        (by fun_prop : Continuous fun r : ℝ => (r : ℂ) * Complex.I).continuousOn
    have hsub : (fun r : ℝ => (r : ℂ) * Complex.I) '' S ⊆ Rᶜ := by
      rintro _ ⟨r, hr, rfl⟩
      exact hoff r hr
    have hy' : (y : ℂ) * Complex.I ∈ connectedComponentIn Rᶜ ((N : ℂ) * Complex.I) :=
      hseg.subset_connectedComponentIn (mem_image_of_mem _ hN) hsub (mem_image_of_mem _ hy)
    rw [← connectedComponentIn_eq hpath] at hy'
    rw [← connectedComponentIn_eq hy']
    exact hzc
  have habove : V ⊆ a.above := fun z hz => by
    refine hfar hoffa (S := Ici (w.height : ℝ)) ordConnected_Ici (Ici_mem_atTop _) ?_
      (w.height : ℝ) self_mem_Ici w.up (hw.up0.trans hz1w.symm) ?_ ?_ z hz
    · rintro r hr ⟨t, ht⟩
      exact hw.ray_up t r hr (by rw [congrFun hva t]; exact ht)
    · simpa using hw.up1
    · rintro s ⟨t, ht⟩
      exact hw.up_off s t (by rw [congrFun hva t]; exact ht.symm)
  have hbelow : V ⊆ c.below := fun z hz => by
    refine hfar hoffc (S := Iic (-(w.height : ℝ))) ordConnected_Iic (Iic_mem_atBot _) ?_
      (-(w.height : ℝ)) self_mem_Iic w.down (hw.down0.trans hz1w.symm) hw.down1 ?_ z hz
    · rintro r hr ⟨t, ht⟩
      exact hw.ray_down t r hr (by rw [congrFun hvc t]; exact ht)
    · rintro s ⟨t, ht⟩
      exact hw.down_off s t (by rw [congrFun hvc t]; exact ht.symm)
  have hVG : V ⊆ a.gapRegion c := fun z hz => ⟨habove hz, hbelow hz⟩
  have hGa : a.gapRegion c ⊆ (range a.pos)ᶜ := fun z hz =>
    connectedComponentIn_subset _ _ hz.1.exists.choose_spec
  have hGc : a.gapRegion c ⊆ (range c.pos)ᶜ := fun z hz =>
    connectedComponentIn_subset _ _ hz.2.exists.choose_spec
  have hcomp : IsComp (a.gapRegion c) V := by
    refine ⟨z1, hVG hz1, Subset.antisymm (hVc.subset_connectedComponentIn hz1 hVG) ?_⟩
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hVo
      ⟨z1, mem_connectedComponentIn (hVG hz1), hz1⟩ ?_
    rintro z ⟨hzcl, hzC⟩
    have hzG : z ∈ a.gapRegion c := connectedComponentIn_subset _ _ hzC
    have hpc : Continuous packed := by
      have e : packed = fun z => pt (dia z) := funext packed_eq
      rw [e]
      exact OnePoint.continuous_coe.comp continuous_dia
    have hmem : packed z ∈ g '' closure half := by
      rw [himage']
      exact map_mem_closure hpc hzcl fun u hu => mem_image_of_mem _ hu
    obtain ⟨x, hx, hxz⟩ := hmem
    -- a point of the closed domain over `packed z`
    have hline : ∀ (s : Side) (d : ℝ → ℂ), N29_1.ProperLine d → ∀ σ τ,
        Wall w.f s (packedPath d) σ τ → packed z ∈ packedPath d '' Icc σ τ → z ∈ range d := by
      rintro s d - σ τ - ⟨t, -, ht⟩
      exact not_packed_line ht
    have hend : x = pole ∨ x = pt 0 → z ∈ range a.pos := by
      intro h
      have e0 := hR.2.2.2.1
      have e1 := hR.2.2.2.2.1
      rcases h with rfl | rfl
      · have : g pole = packedPath a.pos w.walls.1.2 :=
          (fill_at w.f N17_2Chart.pole_mem).trans e1.symm
        exact not_packed_line (this.symm.trans hxz)
      · have : g (pt 0) = packedPath a.pos w.walls.1.1 :=
          (fill_at w.f p0.2).trans e0.symm
        exact not_packed_line (this.symm.trans hxz)
    rw [N29_5.closure_half] at hx
    rcases hx with rfl | ⟨u, hu, rfl⟩
    · exact absurd (hend (Or.inl rfl)) (hGa hzG)
    rcases lt_or_eq_of_le (show 0 ≤ u.im from hu) with him | him
    · have huH : u ∈ H := him
      rw [hgH u huH] at hxz
      have e := congrArg unpack hxz
      rw [unpack_packed, unpack_packed] at e
      exact ⟨u, huH, e⟩
    have hur : ((u.re : ℝ) : ℂ) = u := Complex.ext (by simp) (by simp [← him])
    rcases eq_or_ne u.re 0 with hre | hre
    · rw [hre, Complex.ofReal_zero] at hur
      exact absurd (hend (Or.inr (by rw [← hur]))) (hGa hzG)
    have hgx : g (pt u) = w.f (wallPt u.re) := by
      have h : pt u = (wallPt u.re).1 := by
        change pt u = pt (u.re : ℂ)
        rw [hur]
      rw [h]
      exact fill_at w.f (wallPt u.re).2
    rw [hgx] at hxz
    have key : ∀ (s : Side) (d : ℝ → ℂ), N29_1.ProperLine d → ∀ σ τ,
        Wall w.f s (packedPath d) σ τ → 0 < s.sign * u.re → z ∈ range d := by
      intro s d hd σ τ hwall hsx
      have hE := (line_facts hd).1
      refine hline s d hd σ τ hwall ?_
      rw [← hxz]
      exact closure_arc hE hwall.1 hwall.2.2.1 (wall_dense hE hwall hsx)
    rcases lt_or_gt_of_ne hre with h | h
    · exact absurd (key .left c.pos hc _ _ hL (by simpa [Side.sign] using h)) (hGc hzG)
    · exact absurd (key .right a.pos ha _ _ hR (by simpa [Side.sign] using h)) (hGa hzG)
  -- the walls
  have hwalls : m.walls a.packedLine c.packedLine := by
    have hentry : m.entry = w.f p0 := fill_at w.f p0.2
    have hexit : m.exit = w.f pInf := fill_at w.f N17_2Chart.pole_mem
    have hbank : ∀ s : Side, bank m.chart s = w.f '' (wallPt '' s.ray) := by
      intro s
      unfold bank Side.physicalRay
      rw [image_image, image_image]
      exact image_congr fun x _ => fill_at w.f (wallPt x).2
    have h1 := walls_of_wall ha hw.inj hR
    have h2 := walls_of_wall hc hw.inj hL
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [packedLine_eq, hentry, hexit]
      exact h1.1
    · rw [packedLine_eq, hentry, hexit]
      exact h2.1
    · rw [packedLine_eq, hentry, hexit, hbank]
      exact h1.2
    · rw [packedLine_eq, hentry, hexit, hbank]
      exact h2.2
  have hm : m.incident a c := ⟨hmvalid, hcomp, hwalls⟩
  -- the name of the candidate lens
  have hmproj : m.project w.mark = planeList i := by
    show Complex.exp (m.liftMap w.mark) = planeList i
    rw [hmliftH _ w.mark.2, hLH]
    exact hw.mark_val
  have hmphys : planeList i ∈ m.physical :=
    ⟨z1, hz1, by rw [hz1w]; exact hw.mark_val⟩
  have hmne : {j | planeList j ∈ m.physical}.Nonempty := ⟨i, hmphys⟩
  have hmi : sInf {j | planeList j ∈ m.physical} = i := by
    refine le_antisymm (Nat.sInf_le hmphys) (le_csInf hmne fun j hj => ?_)
    by_contra hlt
    obtain ⟨u, ⟨z, hz, rfl⟩, e⟩ := hj
    exact hw.first j (not_le.1 hlt) ⟨z, hz⟩ (by rw [← hLH]; exact e)
  -- the two lenses have the same domain, banks, ends and mark
  have ho := pinOrder hs
  have hinj := (projection hs).1.injOn
  have hln : planeList i ∈ l.physical := hi ▸ Nat.sInf_mem hne
  have hdom : points l.dom = points m.dom := by
    obtain ⟨u1, hu1, e1⟩ := hln
    obtain ⟨u2, hu2, e2⟩ := hmphys
    obtain ⟨w1, hw1, h1⟩ := hl.2.1
    obtain ⟨w2, hw2, h2⟩ := hm.2.1
    rw [h1] at hu1
    rw [h2] at hu2
    have hu : u1 = u2 :=
      hinj (connectedComponentIn_subset _ _ hu1) (connectedComponentIn_subset _ _ hu2)
        (e1.trans e2.symm)
    rw [h1, h2, connectedComponentIn_eq hu1, connectedComponentIn_eq hu2, hu]
  obtain ⟨x, x', hcell⟩ := (cells hs ho).1 _ hl.2.1
  have el := lens_ends hcell hl rfl
  have em := lens_ends hcell hm hdom.symm
  have bl := two_banks hcell hl rfl
  have bm := two_banks hcell hm hdom.symm
  have hls : ∃ z ∈ H, ‖z‖ = 1 ∧ l.project z = planeList i := by
    have h := hsc
    unfold Lens.scaled at h
    dsimp only at h
    rwa [hi] at h
  obtain ⟨zl, hzl, nl, pl⟩ := hls
  have hmark : l.liftMap zl = m.liftMap w.mark := by
    refine hinj ?_ ?_ (pl.trans hmproj.symm)
    · obtain ⟨u, -, e⟩ := hl.2.1
      have h := (liftMap_diff hl.1).2.2.1 hzl
      rw [e] at h
      exact connectedComponentIn_subset _ _ h
    · rw [hmliftH _ w.mark.2]
      exact hVG hz1
  have hch : EqOn l.chart m.chart (closure half) :=
    chart_eq hl.1 hm.1 hdom (el.1.trans em.1.symm) (el.2.trans em.2.symm)
      (bl.1.trans bm.1.symm) (bl.2.trans bm.2.symm) hzl w.mark.2 nl hw.mark_norm hmark
  exact hch.symm

/-! ### The selection -/

/-- A measurable reading of the closed chart. -/
theorem names_chart (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ))
    (hb : ∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (γ x 0).ground
      ((γ x 0).companion (γ x 1))) (i : ℕ) :
    ∃ F : Ω → SphereMap, (∀ z ∈ closure half, Measurable fun x => F x z) ∧
      ∀ᵐ x ∂P, ∀ l, Tag p (θ 0) (γ x 0).ground i l → EqOn (F x) l.chart (closure half) := by
  have : IsProbabilityMeasure P := hg.2.1
  obtain ⟨y, hy, hya⟩ := exists_groundCode hp hk hg
  have : Nonempty BankMap := ⟨ContinuousMap.const _ pole⟩
  have : Nonempty H := ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩⟩
  obtain ⟨W, hW, hWA⟩ := SupercriticalConformalCovariance.Selection.analytic_uniformization_probability
    (Y := Raw) P hy.measurable_mk (measurableSet_cand i).analyticSet
  refine ⟨fun x => fillChart (hW.mk W x).2.1, fun z hz => ?_, ?_⟩
  · have e : (fun x => fillChart (hW.mk W x).2.1 z) = fun x => (hW.mk W x).2.1 ⟨z, hz⟩ :=
      funext fun x => fill_at _ hz
    rw [e]
    exact (continuous_eval_const (⟨z, hz⟩ : BankDomain)).measurable.comp
      (measurable_fst.comp (measurable_snd.comp hW.measurable_mk))
  filter_upwards [ae_ground_strip hp hk hg hd (ae_sequence hp hk hg), hya, hy.ae_eq_mk,
    hW.ae_eq_mk] with x hx hyx hyeq hWeq l htag
  obtain ⟨b, hs⟩ := hx
  have hcode : ∀ q : ℚ, hy.mk y x q = (sheets p (θ 0) (γ x 0).ground 0).pos (q : ℝ) := by
    intro q
    rw [← hyeq]
    exact hyx q
  have hne : {j | planeList j ∈ l.physical}.Nonempty := physical_nonempty htag.1.1.1
  obtain ⟨r, hr⟩ := exists_cand hs htag.1.1 htag.2.1 htag.2.2 hcode
  have hmem := hWA x ⟨(hy.mk y x, r), hr, rfl⟩
  rw [hWeq] at hmem
  exact cand_unique hs htag.1.1 htag.2.1 htag.2.2 hne hcode hmem

end IGBlueprint.Lib.N29_8
