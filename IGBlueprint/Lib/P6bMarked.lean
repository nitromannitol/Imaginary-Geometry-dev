import IGBlueprint.Lib.P6bInvert
import IGBlueprint.Lib.N35_1Room
import IGBlueprint.Lib.N35_1Marked
import IGBlueprint.Lib.N35_1Swept
import Batteries.Tactic.OpenPrivate

/-!
The two fields of a pair agree on a disk of the domain all of whose labels escape.  The growth,
stopped at its first exit, contains a disk in its trace; a label there is visited, hence escapes;
and the two fields of the inverted domain agree on what the common growth has swept.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.P6b

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N35_1 N21_2 N22_1 N27_5 LQGMetric

open private FineRoom measurable_fine_room from IGBlueprint.Lib.N35_1Room

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {a : ℂ} {m : ℂ → ℝ}
  {θ : ℝ} {z w : ℕ → ℂ} {A B : View U a Ω}

/-! ### A swept disk -/

/-- The first exit of the entrance ray of a domain still contains a disk in its trace. -/
private theorem fine_room (h32_2 : type_of% @IGBlueprint.n32_2)
    (h34_5 : type_of% @IGBlueprint.n34_5) (U : Window) (c : ℂ → ℝ) (hpd : properData U c)
    {V : Window} (hV : exitWindow V U) {J : Measure (ExitPair U)}
    (hJ : ExitPrescription (ordinaryInversion 2) c V J) :
    ∀ᵐ y ∂J, FineRoom V (encodePlane y.1) := by
  obtain ⟨W, -, -, hW⟩ := disk_of_plane (ordinaryInversion 2) good_inversion U V c hpd hV
  have hM : MeasurableSet {y : PlaneCode × Fld W | FineRoom V y.1} :=
    (measurableSet_setOfPred.2 (measurable_fine_room V)).preimage measurable_fst
  refine hW _ hM ?_ J hJ
  filter_upwards [entrance_spread h32_2 h34_5] with q hq i g _
  obtain ⟨hcont, hzero, hunb, hfill⟩ := hq
  set e := liftRay q.1 i with he
  have hec : e ∈ N20_0.planeCont := liftRay_cont hcont i
  have hηe : e.η = q.1.η := rfl
  have hηc : Continuous q.1.η := hcont.1.2
  change FineRoom V (encodePlane (e.exitRay V))
  unfold FineRoom
  rw [decodePlane_encode (exitRay_mem_planeCont hec V)]
  intro a b hab hin
  set T := e.exitTime V with hT
  have hx : ∀ t, (e.exitRay V).η t = q.1.η (min T t) := fun t => rfl
  -- the ray leaves `V`, and not before a certain time
  have hbound : Bornology.IsBounded (points V) := hV.2.2.1.isBounded.subset subset_closure
  have hSne : {s | q.1.η s ∉ points V}.Nonempty := by
    obtain ⟨M, hM⟩ := hbound.exists_norm_le
    obtain ⟨n, hn⟩ := exists_nat_gt M
    obtain ⟨t, ht⟩ := hunb n
    exact ⟨t, fun h => not_lt.2 ((hM _ h).trans hn.le) ht⟩
  have hSbdd : BddBelow {s | q.1.η s ∉ points V} := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 V.isOpen 0 hV.1
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hzero k
    refine ⟨-(N : ℝ), fun s hs => le_of_lt (lt_of_not_ge fun h => hs (hball ?_))⟩
    have hclosed : IsClosed {t : ℝ | ‖q.1.η t‖ ≤ 1 / ((k : ℝ) + 1)} :=
      isClosed_le hηc.norm continuous_const
    have hsub : Iio (-(N : ℝ)) ∩ range ((↑) : ℚ → ℝ) ⊆
        {t : ℝ | ‖q.1.η t‖ ≤ 1 / ((k : ℝ) + 1)} := by
      rintro _ ⟨h1, r, rfl⟩
      exact hN r (le_of_lt h1)
    have hmem : s ∈ closure (Iio (-(N : ℝ)) ∩ range ((↑) : ℚ → ℝ)) := by
      have h1 := Rat.denseRange_cast.open_subset_closure_inter (isOpen_Iio (a := -(N : ℝ)))
      have h2 := closure_mono h1
      rw [closure_closure, closure_Iio] at h2
      exact h2 h
    have h3 := closure_minimal hsub hclosed hmem
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt h3 hk
  have hTmem : q.1.η T ∉ points V :=
    (V.isOpen.isClosed_compl.preimage hηc).csInf_mem hSne hSbdd
  have hbT : (b : ℝ) ≤ T := by
    by_contra h
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (not_le.1 h)
    have h1 := hin r (by exact_mod_cast hr2.le)
    rw [hx, min_eq_left hr1.le] at h1
    exact hTmem h1
  obtain ⟨c₁, c₂, ρ, hρ, h⟩ := hfill a b hab
  refine ⟨c₁, c₂, ρ, hρ, fun v₁ v₂ hv k => ?_⟩
  obtain ⟨t, hat, htb, ht⟩ := h v₁ v₂ hv k
  refine ⟨t, hat, htb, ?_⟩
  rw [hx, min_eq_right ((show (t : ℝ) ≤ b by exact_mod_cast htb).trans hbT)]
  exact ht

lemma around_zero (V : Window) : around V 0 = V := by
  unfold around
  split_ifs with h
  · exact h.symm
  · refine TopologicalSpace.Opens.ext ?_
    show interior {w : ℂ | w + 0 ∈ points V} = points V
    simp only [add_zero, ofPred_mem_eq]
    exact (show IsOpen (points V) from V.isOpen).interior_eq

/-- Up to the first exit the path of the growth is the path of its first stopped ray. -/
lemma atPoint_first (V : Window) (X : Ray) {s : ℝ} (hs : s ≤ Ray.endTime V X 0) :
    Ray.atPoint V 0 X s = (X 0).η s := by
  have h0 : sInf {m | s ≤ Ray.endTime V X m} = 0 := Nat.le_zero.1 (Nat.sInf_le hs)
  unfold Ray.atPoint Ray.atClock
  rw [around_zero, add_zero, h0]
  show (X 0).η (min s s) = (X 0).η s
  rw [min_self]

/-- A disk of the domain whose labels escape, and which the growth has swept after inversion. -/
theorem room (h6 : StayStmt) (d : Pair P m θ z w A B) :
    ∀ᵐ x ∂P, ∃ o s, (0 < s ∧ ball o s ⊆ points U ∧
      ∃ n, MapsTo (push a) (ball o s) (Ray.code (Dt U a) (A.growth x) n).finiteTrace) ∧
      ∀ i, w i ∈ ball o s → Esc U a (A.sample.additional w x) i := by
  have h := d.dom
  have hlaw := d.l.2.1
  set c := nu a m (shift351 θ) with hc
  have hpd : properData (Dt U a) c := (domainStmt U a m h).2.1 _
  have hp : (ordinaryInversion 2).good := good_inversion
  have hn := n22_1 (ordinaryInversion 2) (Dt U a) c hp hpd
  have hex : Exhausts (Dt U a) (exhauster (Dt U a)) := Classical.epsilon_spec hn.2.1
  have hmax : Maximal (ordinaryInversion 2) (Dt U a) c (exhauster (Dt U a))
      (maximal (ordinaryInversion 2) (Dt U a) c) :=
    Classical.epsilon_spec (hn.2.2.1 _ hex).exists
  obtain ⟨-, -, hlevel⟩ := hmax
  have hfine : ∀ᵐ x ∂P, (A.growth x 0).stoppedAt (exhauster (Dt U a) 0) ∧
      (A.growth x 0).admissibleTo ((A.growth x 0).exitTime (exhauster (Dt U a) 0)) ∧
      (A.growth x 0) ∈ N20_0.planeCont ∧
      FineRoom (exhauster (Dt U a) 0) (encodePlane (A.growth x 0)) := by
    have hpres : ExitPrescription (ordinaryInversion 2) c (exhauster (Dt U a) 0)
        (exitJoint (ordinaryInversion 2) c (exhauster (Dt U a) 0) (Dt U a)) :=
      Classical.epsilon_spec (hn.1 _ (hex.1 0).1).1.exists
    have h : ∀ᵐ y ∂exitJoint (ordinaryInversion 2) c (exhauster (Dt U a) 0) (Dt U a),
        y.1.stoppedAt (exhauster (Dt U a) 0) ∧
          y.1.admissibleTo (y.1.exitTime (exhauster (Dt U a) 0)) ∧ y.1 ∈ N20_0.planeCont ∧
          FineRoom (exhauster (Dt U a) 0) (encodePlane y.1) := by
      filter_upwards [hpres.2.1, N22_1.exit_continuous hpres,
        fine_room IGBlueprint.n32_2 IGBlueprint.n34_5 (Dt U a) c hpd (hex.1 0).1 hpres]
        with y h1 h2 h3
      exact ⟨h1.1, h1.2.1, h2, h3⟩
    rw [← (hlevel 0).2] at h
    have h' := ae_of_ae_map (hlevel 0).1 h
    rw [← hlaw.2] at h'
    exact ae_of_ae_map hlaw.1 h'
  filter_upwards [hfine, h6 d A d.l] with x hx hout
  obtain ⟨hstop, hadm, hcont, hfill⟩ := hx
  set X := A.growth x with hX
  set V := exhauster (Dt U a) 0 with hV
  set T := (X 0).exitTime V with hT
  obtain ⟨q, hqT⟩ := exists_rat_lt T
  obtain ⟨p, hpq⟩ := exists_rat_lt (q : ℝ)
  have hpq' : p < q := by exact_mod_cast hpq
  have hin : ∀ u : ℝ, u ≤ q → (X 0).η u ∈ points V := fun u hu =>
    hstop.2.1 u (hu.trans_lt hqT)
  have hdec : decodePlane (encodePlane (X 0)) = X 0 := decodePlane_encode hcont
  have hF : Fills (X 0).η p q := by
    have h := hfill p q hpq'
    rw [hdec] at h
    exact h fun r hr => hin r (by exact_mod_cast hr)
  have hηc : Continuous (X 0).η := hcont.1.2
  set O := interior ((X 0).η '' Icc (p : ℝ) q) with hO
  have hOne : O.Nonempty := (fills_iff hηc hpq').1 hF
  have hOD : O ⊆ dt U a := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := interior_subset hy
    rw [← points_Dt h]
    exact (hex.1 0).1.2.2.2 (subset_closure (hin u hu.2))
  obtain ⟨ζ, hζO, hζ0⟩ : ∃ ζ ∈ O, ζ ≠ 0 := by
    obtain ⟨y, hy⟩ := hOne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
    by_cases hy0 : y = 0
    · have h2 : ((ε/2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      refine ⟨((ε/2 : ℝ) : ℂ), hball ?_, h2⟩
      rw [hy0, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    · exact ⟨y, hy, hy0⟩
  set v0 := back a ζ with hv0
  have hv0U : v0 ∈ points U := (hOD hζO).resolve_left hζ0
  have hpush : push a v0 = ζ := push_back ζ
  have hcontOn : ContinuousOn (push a) (points U) := by
    refine (continuousOn_id.sub continuousOn_const).inv₀ fun v hv h0 => ?_
    have e : v = a := sub_eq_zero.1 h0
    exact h.centre (e ▸ hv)
  have hopen : IsOpen (points U ∩ push a ⁻¹' O) :=
    hcontOn.isOpen_inter_preimage U.isOpen isOpen_interior
  obtain ⟨s, hs, hball⟩ := Metric.isOpen_iff.1 hopen v0 ⟨hv0U, by
    show push a v0 ∈ O
    rw [hpush]; exact hζO⟩
  have htrace : (Ray.code (Dt U a) X 0).finiteTrace = (X 0).trace T :=
    N26_1Fin.finiteTrace_prefix hadm.1
  refine ⟨v0, s, ⟨hs, fun v hv => (hball hv).1, 0, ?_⟩, fun i hi => ?_⟩
  · intro v hv
    obtain ⟨u, hu, e⟩ := interior_subset (hball hv).2
    rw [htrace]
    exact mem_insert_of_mem _ ⟨u, hu.2.trans hqT.le, e⟩
  · obtain ⟨u, hu, e⟩ := interior_subset (hball hi).2
    have huT : u ≤ Ray.endTime (Dt U a) X 0 := hu.2.trans hqT.le
    refine hout i u ⟨⟨0, huT⟩, ?_⟩
    rw [atPoint_first _ _ huT]
    exact e

/-! ### Equal fields on what the growth has swept -/

lemma coe_asTest_le {V W : Window} (hWV : W ≤ V) (φ : Test W) :
    (asTest V φ : ℂ → ℝ) = φ := coe_asTest351 hWV φ

/-- On equal growth the two fields of the inverted domain agree on every swept window. -/
theorem inv_eq (h7 : SameStmt) (h9 : DivStmt) (d : Pair P m θ z w A B) {W : Window}
    (hW : W ≤ Dt U a) (n : ℕ) :
    ∀ᵐ x ∂P, points W ⊆ (Ray.code (Dt U a) (A.growth x) n).finiteTrace →
      ∀ φ : Test W, A.inv x (asTest (Dt U a) φ) = B.inv x (asTest (Dt U a) φ) := by
  have h := d.dom
  set c := nu a m (shift351 θ) with hc
  have hpd : properData (Dt U a) c := (domainStmt U a m h).2.1 _
  have hp : (ordinaryInversion 2).good := good_inversion
  have hr : 0 < (ordinaryInversion 2).r := N21_2.seed_r_pos hp
  have hn := n22_1 (ordinaryInversion 2) (Dt U a) c hp hpd
  have hE : Exhausts (Dt U a) (exhauster (Dt U a)) := Classical.epsilon_spec hn.2.1
  have hJ : Maximal (ordinaryInversion 2) (Dt U a) c (exhauster (Dt U a))
      (maximal (ordinaryInversion 2) (Dt U a) c) :=
    Classical.epsilon_spec (hn.2.2.1 _ hE).exists
  have hdiv := h9 U a m h (shift351 θ) _ hJ
  have one : ∀ j : CoordJ, ∀ᵐ x ∂P,
      points W ⊆ (Ray.code (Dt U a) (A.growth x) n).finiteTrace →
      A.inv x (asTest (Dt U a) (comb W j)) = B.inv x (asTest (Dt U a) (comb W j)) := by
    intro j
    obtain ⟨G, _, hG⟩ := swept_read351 (ordinaryInversion 2) hp hr (Dt U a) _ hpd hE hJ hdiv n
      (asTest (Dt U a) (comb W j))
    have hsupp : tsupport (asTest (Dt U a) (comb W j)) ⊆ points W := by
      rw [coe_asTest_le hW]
      exact (comb W j).tsupport_subset
    have side : ∀ V : View U a Ω, Law P m θ z w V →
        ∀ᵐ x ∂P, tsupport (asTest (Dt U a) (comb W j)) ⊆
          (Ray.code (Dt U a) (V.growth x) n).finiteTrace →
          V.inv x (asTest (Dt U a) (comb W j)) = G (Ray.code (Dt U a) (V.growth x)) := by
      intro V hV
      have hlaw := hV.2.1
      have hG' := hG
      rw [← hc] at hlaw
      rw [← hlaw.2] at hG'
      exact ae_of_ae_map hlaw.1 hG'
    filter_upwards [side A d.l, side B d.r, h7 d] with x hA hB hcode hsub
    have hsA := hsupp.trans hsub
    rw [hA hsA, hB (hcode ▸ hsA), hcode]
  filter_upwards [ae_all_iff.2 one] with x hx hsub
  exact restrict_eq_of_comb351 hW _ _ fun j => hx j hsub

/-! ### Back to the domain -/

/-- The preimage of a ball under the chart. -/
def pushed (a o : ℂ) (s : ℝ) : Set ℂ := {y | y ≠ 0 ∧ back a y ∈ ball o s}

lemma isOpen_pushed (o : ℂ) (s : ℝ) : IsOpen (pushed a o s) := by
  have hc : ContinuousOn (back a) ({0}ᶜ : Set ℂ) :=
    continuousOn_const.add (continuousOn_inv₀.mono fun _ h => h)
  exact hc.isOpen_inter_preimage isOpen_compl_singleton isOpen_ball

/-- A test on a ball of the domain has a test on the preimage of the ball as its pull back. -/
theorem pull_test {o : ℂ} {s : ℝ} (ha : a ∉ ball o s) (ψ : Test U) (hψ : tsupport ψ ⊆ ball o s) :
    ∃ φ : Test (win (pushed a o s)), ∀ y, φ y =
      if y = 0 then 0 else ψ (back a y) * (‖y‖ ^ 4)⁻¹ := by
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℝ, f = fun y =>
      if y = 0 then 0 else ψ (back a y) * (‖y‖ ^ 4)⁻¹ := ⟨_, rfl⟩
  have hva : ∀ v ∈ tsupport ψ, v - a ≠ 0 := fun v hv h0 =>
    ha (sub_eq_zero.1 h0 ▸ hψ hv)
  have hK : IsCompact (push a '' tsupport ψ) :=
    ψ.hasCompactSupport.image_of_continuousOn
      ((continuousOn_id.sub continuousOn_const).inv₀ hva)
  have hKW : push a '' tsupport ψ ⊆ pushed a o s := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨inv_ne_zero (hva v hv), by rw [back_push]; exact hψ hv⟩
  have hsup : Function.support f ⊆ push a '' tsupport ψ := by
    intro y hy
    rw [Function.mem_support, hf] at hy
    by_cases h0 : y = 0
    · exact absurd (by simp [h0]) hy
    simp only [ite_eq_right h0] at hy
    exact ⟨back a y, subset_tsupport _ (left_ne_zero_of_mul hy), push_back y⟩
  have hts : tsupport f ⊆ push a '' tsupport ψ := closure_minimal hsup hK.isClosed
  have hcs : HasCompactSupport f := IsCompact.of_isClosed_subset hK (isClosed_tsupport f) hts
  have h0K : (0:ℂ) ∉ push a '' tsupport ψ := fun h => (hKW h).1 rfl
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x = 0
    · have : f =ᶠ[𝓝 x] fun _ => 0 := by
        rw [hx]
        exact (notMem_tsupport_iff_eventuallyEq.1 fun h => h0K (hts h))
      exact contDiffAt_const.congr_of_eventuallyEq this
    have e : f =ᶠ[𝓝 x] fun y => ψ (a + y⁻¹) * ((‖y‖ ^ 2) ^ 2)⁻¹ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      rw [hf]
      simp only [ite_eq_right (show y ≠ 0 from hy), back]
      congr 2
      ring
    refine ContDiffAt.congr_of_eventuallyEq ?_ e
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : ℂ => a + y⁻¹) x :=
      contDiffAt_const.add (ContDiffAt.inv contDiffAt_id hx)
    refine (ψ.contDiff.contDiffAt.comp x h1).mul
      ((ContDiffAt.pow (contDiffAt_id.norm_sq ℝ) 2).inv ?_)
    exact pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.2 hx))
  have hsupp : tsupport f ⊆ (win (pushed a o s) : Set ℂ) := by
    rw [N29_7.points_win (isOpen_pushed o s)]
    exact hts.trans hKW
  refine ⟨⟨f, hsm, hcs, hsupp⟩, fun y => ?_⟩
  exact congrFun hf y

/-- The two fields of the domain agree on every ball swept by the growth. -/
theorem marked (h7 : SameStmt) (h9 : DivStmt) (d : Pair P m θ z w A B) :
    ∀ᵐ x ∂P, ∀ o s, (0 < s ∧ ball o s ⊆ points U ∧
      ∃ n, MapsTo (push a) (ball o s) (Ray.code (Dt U a) (A.growth x) n).finiteTrace) →
      Represents (A.sample.field x - B.sample.field x) (ball o s) (fun _ => 0) := by
  have h := d.dom
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have := hTc.to_subtype
  have hpunct : ∀ (o : ℂ) (s : ℝ), ball o s ⊆ points U → pushed a o s ⊆ dt U a \ {0} :=
    fun o s hs y hy => ⟨Or.inr (hs hy.2), by simpa using hy.1⟩
  have hsw : ∀ᵐ x ∂P, ∀ q : T, ∀ t : ℚ, ∀ n : ℕ, ball (q:ℂ) t ⊆ points U →
      pushed a q t ⊆ (Ray.code (Dt U a) (A.growth x) n).finiteTrace →
      ∀ φ : Test (win (pushed a q t)),
        A.inv x (asTest (Dt U a) φ) = B.inv x (asTest (Dt U a) φ) := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun t => ae_all_iff.2 fun n => ?_
    by_cases hs : ball (q:ℂ) t ⊆ points U
    swap
    · exact ae_of_all _ fun x h1 => absurd h1 hs
    have hW : win (pushed a q t) ≤ Dt U a := by
      intro y hy
      have hy' : y ∈ pushed a q t := interior_subset hy
      change y ∈ points (Dt U a)
      rw [points_Dt h]
      exact (hpunct _ _ hs hy').1
    filter_upwards [inv_eq h7 h9 d hW n] with x hx _ hsub
    have e : points (win (pushed a q t)) = pushed a q t :=
      N29_7.points_win (isOpen_pushed _ _)
    exact hx (by rw [e]; exact hsub)
  filter_upwards [hsw, d.l.2.2, d.r.2.2] with x hx hA hB o s hS ψ hψ
  obtain ⟨hs0, hsU, n, hmaps⟩ := hS
  -- a rational ball between the support of the test and the swept disk
  obtain ⟨q, t, hψt, hts⟩ : ∃ q : T, ∃ t : ℚ, tsupport ψ ⊆ ball (q:ℂ) t ∧
      ball (q:ℂ) t ⊆ ball o s := by
    obtain ⟨s', hs', hψs⟩ := exists_lt_subset_ball ψ.hasCompactSupport.isClosed hψ
    obtain ⟨ε, hε, hεs⟩ : ∃ ε : ℝ, 0 < ε ∧ ε = (s - max s' 0)/3 :=
      ⟨_, div_pos (sub_pos.2 (max_lt hs' hs0)) (by norm_num), rfl⟩
    obtain ⟨q, hqT, hq⟩ := hTd.exists_dist_lt o hε
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (show max s' 0 + ε < s - ε by
      rw [hεs]; linarith [max_lt hs' hs0])
    refine ⟨⟨q, hqT⟩, t, hψs.trans (ball_subset_ball' ?_), ball_subset_ball' ?_⟩
    · have := le_max_left s' 0
      linarith
    · rw [dist_comm] at hq
      linarith
  have hsq : ball (q:ℂ) t ⊆ points U := hts.trans hsU
  have htr : pushed a q t ⊆ (Ray.code (Dt U a) (A.growth x) n).finiteTrace := by
    intro y hy
    have := hmaps (hts hy.2)
    rwa [push_back] at this
  obtain ⟨φ, hφ⟩ := pull_test (fun h' => h.centre (hsq h')) ψ hψt
  have hW : win (pushed a q t) ≤ punct U a := by
    intro y hy
    have hy' : y ∈ pushed a q t := interior_subset hy
    change y ∈ points (punct U a)
    rw [points_punct h]
    exact hpunct _ _ hsq hy'
  have hsame := hx q t n hsq htr φ
  have hcoe : (asTest (punct U a) φ : ℂ → ℝ) = φ := coe_asTest_le hW φ
  have hside : ∀ (V : View U a Ω),
      PullAdd (back a) (fun _ => shift351 θ)
        (-(V.sample.field x)) (restrictField (punct U a) (V.inv x)) →
      V.inv x (asTest (Dt U a) φ) = -(V.sample.field x ψ) + ∫ y, shift351 θ * φ y := by
    intro V hV
    obtain ⟨χ, _, hχ, hk⟩ := hV (asTest (punct U a) φ)
    have hχψ : χ = ψ := by
      refine DFunLike.ext _ _ fun v => ?_
      by_cases hv : v ∈ points U
      swap
      · rw [image_eq_zero_of_notMem_tsupport fun c => hv (χ.tsupport_subset c),
          image_eq_zero_of_notMem_tsupport fun c => hv (ψ.tsupport_subset c)]
      have hva : v - a ≠ 0 := fun h0 => h.centre (sub_eq_zero.1 h0 ▸ hv)
      obtain ⟨y, hy⟩ : ∃ y : ℂ, y = push a v := ⟨_, rfl⟩
      have hy0 : y ≠ 0 := hy ▸ inv_ne_zero hva
      have hfy : back a y = v := by rw [hy, back_push]
      have hyD : y ∈ points (punct U a) := by
        rw [points_punct h]
        exact ⟨Or.inr (hfy.symm ▸ hv), by simpa using hy0⟩
      have h1 := hχ y hyD
      have hder : deriv (back a) y = -(y ^ 2)⁻¹ :=
        ((hasDerivAt_inv hy0).const_add a).deriv
      have hnorm : ‖-(y ^ 2)⁻¹‖ ^ 2 = (‖y‖ ^ 4)⁻¹ := by
        rw [norm_neg, norm_inv, norm_pow, inv_pow]
        ring
      rw [hder, hnorm, hfy, show (asTest (punct U a) φ) y = φ y from congrFun hcoe y, hφ y,
        ite_eq_right hy0, hfy] at h1
      exact mul_right_cancel₀ (inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 hy0))) h1
    have e1 : restrictField (punct U a) (V.inv x) (asTest (punct U a) φ) =
        V.inv x (asTest (Dt U a) φ) := by
      rw [N4_7.restrictField_apply (punct_le h)]
      congr 1
      refine DFunLike.ext _ _ fun y => ?_
      rw [coe_asTest_le (punct_le h), hcoe, coe_asTest_le (hW.trans (punct_le h))]
    rw [← e1, hk, hχψ, hcoe]
    rfl
  have e1 := hside A hA
  have e2 := hside B hB
  have : A.sample.field x ψ = B.sample.field x ψ := by linarith
  show A.sample.field x ψ - B.sample.field x ψ = ∫ y, (0:ℝ) * ψ y
  simp [this]

/-- **The two fields agree on a disk all of whose labels escape.** -/
theorem swept (h6 : StayStmt) (h7 : SameStmt) (h9 : DivStmt) (d : Pair P m θ z w A B) :
    ∀ᵐ x ∂P, ∃ o s, 0 < s ∧ ball o s ⊆ points U ∧
      (∀ i, w i ∈ ball o s → Esc U a (A.sample.additional w x) i) ∧
      Represents (A.sample.field x - B.sample.field x) (ball o s) (fun _ => 0) := by
  filter_upwards [room h6 d, marked h7 h9 d] with x hr hm
  obtain ⟨o, s, hs, ho⟩ := hr
  exact ⟨o, s, hs.1, hs.2.1, ho, hm o s hs⟩

end IGBlueprint.Lib.P6b
