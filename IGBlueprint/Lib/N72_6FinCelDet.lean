import IGBlueprint.Lib.N72_6FinPtA
import IGBlueprint.Lib.N72_6FinLclCod
import IGBlueprint.Lib.N72_5FinLap
import IGBlueprint.Lib.N72_6FinCelRul
import IGBlueprint.Lib.N72_6FinCelHgt
import IGBlueprint.Lib.N72_6FinCelTrn
import IGBlueprint.Lib.N72_6FinCelDat

/-!
# Node 72.6, the cells: a cell from the rule of the banks

`LRule p s B o`: the bank `B` of the side `s` at the time `o`. If it runs along the real line around `o`, it does so in one direction `σ`, and off the marks the height of the
cover is there in the range of a flow line of the side `s` in the direction `σ`; if it leaves the line at `o`, the point is a mark. `cell_of`: if both banks have this rule at
all times, every disk of the band has a cell. This is not random, and no condition on `p.c` is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_6Fin.Cel

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N50_2Fin (Gst)
open IGBlueprint.Lib.N57_2Fin (Arc0)
open IGBlueprint.Lib.N66_1Fin (Clk cell_clk sgn_tend sgn_sq ends frontier_fin front_real)

/-- **The rule of a bank on the real line of the cover.** -/
structure LRule (p : ConeProfile) (s : Side) (B : ℝ → Sph) (o : ℝ) : Prop where
  inside : Rn B o → ∀ t : ℝ, B o = realPt t → ∃ σ : Side, Dir B o σ t ∧
    (¬p.realMark t → σ.sign * (p.coverHeight t + s.θ * chi (dual p.K)) ≤ -lam (dual p.K))
  ends : Ends B o → ∀ t : ℝ, B o = realPt t → p.realMark t

variable {p : ConeProfile} {x : DiskPair} {Z : BankPair} {C : Chamber} {f : SphereMap}

/-- The band of the cone as a band of 50.2. -/
theorem gst (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C f) : Gst Z (p.lift x) C f := by
  obtain ⟨⟨-, hs, -⟩, hfin, ⟨hord, -, hcl, hhalf⟩, -⟩ := h
  have h0 : ∀ s, (Z s).run 0 = pt 0 := fun s => (hord.1 s).2.1.trans hfin
  have h1 : ∀ s, (Z s).run 1 = pole := fun s => (hord.1 s).2.2.trans hs
  refine ⟨hord, fun s => ⟨(hord.1 s).1, h0 s, fun z hz => hcl (Or.inr ?_), fun t ht e => ?_⟩, h1, hC, hhalf C hC, hf⟩
  · cases s
    · exact Or.inl hz
    · exact Or.inr hz
  · exact ht.2.ne ((hord.1 s).1 ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans (h1 s).symm))

/-- A real point which is not zero goes to the circle. -/
theorem real_circle {t : ℝ} (ht : t ≠ 0) : coneProjection (realPt t) ∈ frontier disc := by
  have h0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  rw [N72_5Fin.frontier_disc_eq]
  refine ⟨_, ?_, (cone_pt h0).symm⟩
  rw [mem_sphere_zero_iff_norm, Complex.norm_exp]
  have : (coverTurn (t : ℂ)).re = 0 := by simp [coverTurn, Complex.div_re]
  rw [this, Real.exp_zero]

theorem zero_circle : coneProjection (pt 0) ∉ frontier disc := by
  rw [N72_5Fin.cone_zero, N72_5Fin.frontier_disc_eq]
  rintro ⟨w, hw, e⟩
  rw [OnePoint.coe_injective e, mem_sphere_zero_iff_norm, norm_zero] at hw
  exact zero_ne_one hw

/-- A point of the closed half-plane over the circle is real or the pole. -/
theorem circle_real {z : Sph} (hz : z ∈ closure half) (hp : z ≠ pole) (h : coneProjection z ∈ frontier disc) : z ∈ range realPt := by
  refine (front_real hp).1 ⟨hz, fun h1 => ?_⟩
  obtain ⟨v, hv, rfl⟩ := interior_subset h1
  rw [cone_pt (ne0 hv), N72_5Fin.frontier_disc_eq] at h
  obtain ⟨w, hw, e⟩ := h
  rw [OnePoint.coe_injective e, mem_sphere_zero_iff_norm, Complex.norm_exp, Real.exp_eq_one_iff] at hw
  have h2 : (coverTurn v).re = -(v.im / Complex.normSq v) := by simp [coverTurn, Complex.div_re, neg_div]
  have h3 : 0 < v.im / Complex.normSq v := div_pos hv (Complex.normSq_pos.2 (ne0 hv))
  linarith

/-- **The banks do not come to the circle near zero.** -/
theorem off_zero (h : shape p x Z) (s : Side) : ∃ δ > 0, ∀ t : ℝ, t ≠ 0 → realPt t ∈ (Z s).trace → δ ≤ |t| := by
  have hA := Lcl.arm_of h s
  have hc := Lcl.arm_cont hA
  set K : Set ℝ := {u ∈ Icc (0 : ℝ) 1 | coneProjection ((Z s).run u) ∈ frontier disc}
  have hK : IsCompact K := by
    refine isCompact_Icc.of_isClosed_subset ?_ fun u hu => hu.1
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_frontier
  have hO : IsOpen ((Z s).run '' K)ᶜ := (hK.image (N59_2Fin.continuous_run (Z s))).isClosed.isOpen_compl
  have h0 : realPt 0 ∈ ((Z s).run '' K)ᶜ := by
    rintro ⟨u, hu, e⟩
    have h1 := hu.2
    rw [e, N7_3Fin.realPt_zero] at h1
    exact zero_circle h1
  have hR : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 (hO.preimage hR) 0 h0
  refine ⟨δ, hδ, fun t ht hm => ?_⟩
  by_contra hn
  obtain ⟨u, hu, e⟩ := hm
  refine h2 (show t ∈ ball 0 δ by rw [mem_ball, Real.dist_eq, sub_zero]; exact not_le.1 hn) ⟨u, ⟨hu, ?_⟩, e⟩
  rw [e]; exact real_circle ht

/-- **A cell from the rule of the banks.** -/
theorem cell_of (hp : p.good) (hr : p.a₀ ≤ p.r) (h : shape p x Z) (hR : ∀ s : Side, ∀ e ∈ Ioo (0 : ℝ) 1, LRule p s (Z s).run e) (hC : C ∈ Z.disks) :
    ∃ d, Cell p Z C d := by
  obtain ⟨f, hfit⟩ := hC.2.2.2
  have G := gst h hC hfit
  obtain ⟨τ, hτ⟩ := turn_of G
  set j : Set ℝ := interior {y : ℝ | coneProjection (f (realPt y)) ∈ frontier disc}
  have hjo : IsOpen j := isOpen_interior
  have hRc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  choose φ Q using fun s => cell_clk (d := ⟨f, τ, ⟨fun _ => 0, ∅⟩⟩) G s
  have hrun : ∀ (s : Side), ∀ v > 0, (Z s).run (φ s v) = f (realPt (s.sign * v)) := fun s => (Q s).run
  have hmem : ∀ (s : Side), ∀ v > 0, φ s v ∈ Ioo (0 : ℝ) 1 := fun s => (Q s).mem
  have hne : ∀ (s : Side), ∀ v > 0, f (realPt (s.sign * v)) ≠ pole ∧ f (realPt (s.sign * v)) ≠ pt 0 ∧ f (realPt (s.sign * v)) ∈ closure half := fun s v hv => by
    have hA := G.arc s
    have hm := hmem s v hv
    rw [← hrun s v hv]
    exact ⟨hA.fin _ (Ioo_subset_Ico_self hm), fun e => hm.1.ne' (hA.simple (Ioo_subset_Icc_self hm) ⟨le_rfl, zero_le_one⟩ (e.trans hA.zero.symm)),
      hA.half ⟨_, Ioo_subset_Icc_self hm, rfl⟩⟩
  have hreal : ∀ (s : Side), ∀ v > 0, coneProjection (f (realPt (s.sign * v))) ∈ frontier disc ↔ f (realPt (s.sign * v)) ∈ range realPt := fun s v hv => by
    obtain ⟨h1, h2, h3⟩ := hne s v hv
    refine ⟨circle_real h3 h1, ?_⟩
    rintro ⟨t, ht⟩
    rw [← ht]
    exact real_circle fun e => h2 (by rw [← ht, e, N7_3Fin.realPt_zero])
  have hray : ∀ x : ℝ, x ≠ 0 → ∃ s : Side, ∃ v > 0, x = s.sign * v := fun x hx => by
    obtain ⟨s, hs⟩ := N9_3Fin.sign_pos_or hx
    exact ⟨s, s.sign * x, hs, (sgn_sq s x).symm⟩
  have hj : ∀ (s : Side), ∀ v > 0, s.sign * v ∈ j ↔ ∀ᶠ r in 𝓝 v, f (realPt (s.sign * r)) ∈ range realPt := fun s v hv => by
    have hs0 : Continuous fun r : ℝ => s.sign * r := continuous_const.mul continuous_id
    constructor
    · intro h1
      filter_upwards [hs0.continuousAt.eventually (hjo.mem_nhds h1), Ioi_mem_nhds hv] with r h2 h3
      exact (hreal s r h3).1 (interior_subset (s := {y : ℝ | coneProjection (f (realPt y)) ∈ frontier disc}) h2)
    · intro h1
      refine mem_interior_iff_mem_nhds.2 ?_
      have h3 := sgn_tend s v
      filter_upwards [h3.eventually h1, h3.eventually (Ioi_mem_nhds hv)] with z hz hz0
      have := (hreal s _ hz0).2 hz
      rwa [sgn_sq] at this
  -- the clock and the rule
  have hck : ∀ (s : Side), ∀ v > 0, Ck (φ s) v := fun s v hv =>
    ck_of ((Q s).cont.mono fun r hr => show 0 < r by linarith [hr.1]) ((Q s).mono.mono fun r hr => show 0 < r by linarith [hr.1]) (c := v / 2) (d := v + 1)
      ⟨by linarith, by linarith⟩
  have hev : ∀ (s : Side), ∀ v > 0, (Z s).run ∘ φ s =ᶠ[𝓝 v] fun r => f (realPt (s.sign * r)) := fun s v hv => by
    filter_upwards [Ioi_mem_nhds hv] with r hr using hrun s r hr
  -- the traced intervals
  have hin : ∀ (s : Side), ∀ v > 0, s.sign * v ∈ j → ∀ t : ℝ, f (realPt (s.sign * v)) = realPt t → 0 < s.sign * t ∧
      (¬p.realMark t → -(lam p.K * (crit p.K + 3)) < s.sign * p.coverHeight t ∧ s.sign * p.coverHeight t ≤ -lam p.K) := fun s v hv hjv t ht => by
    have h1 := (hj s v hv).1 hjv
    obtain ⟨-, -, h2⟩ := (hτ ⟨fun _ => 0, ∅⟩).2 s v hv h1
    obtain ⟨h3, h4⟩ := h2 t ht
    refine ⟨h3, fun hm => ⟨low_side hp hr h3 hm, ?_⟩⟩
    have h5 : Rn (Z s).run (φ s v) := ((hck s v hv).rn).1 ((rn_congr (hev s v hv)).2 h1)
    obtain ⟨σ, h6, h7⟩ := (hR s _ (hmem s v hv)).inside h5 t ((hrun s v hv).trans ht)
    have h8 := (dir_congr (hev s v hv)).1 (((hck s v hv).dir).2 h6)
    obtain ⟨r, ⟨h9, h10⟩, h11⟩ := ((h4.and h8).and ((hj s v hv).1 hjv |>.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨t', ht'⟩ := h11
    have k1 := h9 t' ht'.symm
    have k2 := h10 t' ht'.symm
    have e : σ = s := by
      cases s <;> cases σ <;> simp only [Side.sign] at k1 k2 <;> first | rfl | (exfalso; linarith)
    rw [e] at h7
    exact up_side hp.1 (h7 hm)
  -- the real coordinate
  set Y : ℝ → ℝ := fun x => (value (f (realPt x))).re with hY
  have hYe : ∀ {x t : ℝ}, f (realPt x) = realPt t → Y x = t := fun {x t} e => by
    show (value (f (realPt x))).re = t
    rw [e]; exact Complex.ofReal_re t
  have hYr : ∀ (s : Side), ∀ v > 0, f (realPt (s.sign * v)) ∈ range realPt → f (realPt (s.sign * v)) = realPt (Y (s.sign * v)) := fun s v _ h1 => by
    obtain ⟨t, ht⟩ := h1
    rw [hYe ht.symm, ht]
  have hinj : ∀ {x x' : ℝ}, f (realPt x) = f (realPt x') → x = x' := fun {x x'} e =>
    Complex.ofReal_injective (OnePoint.coe_injective (hfit.1.2 (N7_3Fin.realPt_mem x) (N7_3Fin.realPt_mem x') e))
  have hfc : Continuous fun x : ℝ => f (realPt x) := hfit.1.1.1.2.comp_continuous hRc fun x => N7_3Fin.realPt_mem x
  -- the point zero
  have h0j : (0 : ℝ) ∉ j := fun h0 => by
    have hp0 : f (realPt 0) ≠ pole := by
      have := G.val (z := ((0 : ℝ) : ℂ)) (real_H 0)
      show f (pt ((0 : ℝ) : ℂ)) ≠ pole
      rw [← this]; exact OnePoint.coe_ne_infty _
    have hsm : ∀ s : Side, ContinuousAt (fun v : ℝ => s.sign * v) 0 := fun s => (continuous_const.mul continuous_id).continuousAt
    have hjn : ∀ s : Side, ∀ᶠ v in 𝓝[>] (0 : ℝ), s.sign * v ∈ j := fun s =>
      ((hsm s).eventually (by show j ∈ 𝓝 (s.sign * 0); rw [mul_zero]; exact hjo.mem_nhds h0)).filter_mono nhdsWithin_le_nhds
    have hY0 : ContinuousAt Y 0 := Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp (g := value) (N59_2Fin.continuousAt_value' hp0) hfc.continuousAt)
    have hs2 : ∀ s : Side, 0 ≤ s.sign * Y 0 := fun s => by
      have h1 : Tendsto (fun v => s.sign * Y (s.sign * v)) (𝓝[>] (0 : ℝ)) (𝓝 (s.sign * Y 0)) := by
        have h2 : Tendsto (fun v : ℝ => s.sign * v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have := (hsm s).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)); rwa [mul_zero] at this
        exact (hY0.tendsto.comp h2).const_mul _
      refine ge_of_tendsto h1 ?_
      filter_upwards [hjn s, self_mem_nhdsWithin] with v h2 h3
      exact (hin s v h3 h2 _ (hYr s v h3 ((hj s v h3).1 h2).self_of_nhds)).1.le
    have hz : f (realPt 0) ∈ closure half := by
      refine isClosed_closure.mem_of_tendsto (hfc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      have := (hne .right v hv).2.2
      rwa [show Side.right.sign * v = v from one_mul v] at this
    have h0c : coneProjection (f (realPt 0)) ∈ frontier disc := interior_subset (s := {y : ℝ | coneProjection (f (realPt y)) ∈ frontier disc}) h0
    obtain ⟨t, ht⟩ := circle_real hz hp0 h0c
    have h3 : t = 0 := by
      have h4 := hs2 .left
      have h5 := hs2 .right
      rw [hYe ht.symm] at h4 h5
      have h4 : 0 ≤ (-1 : ℝ) * t := h4
      have h5 : 0 ≤ (1 : ℝ) * t := h5
      linarith
    rw [← ht, h3, N7_3Fin.realPt_zero] at h0c
    exact zero_circle h0c
  -- finitely many marks
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ s, ∀ t : ℝ, t ≠ 0 → realPt t ∈ (Z s).trace → δ ≤ |t| := by
    choose δ h1 h2 using off_zero h
    refine ⟨min (δ .left) (δ .right), lt_min (h1 _) (h1 _), fun s t ht hm => ?_⟩
    cases s
    · exact (min_le_left _ _).trans (h2 _ t ht hm)
    · exact (min_le_right _ _).trans (h2 _ t ht hm)
  set M : Set ℝ := {t : ℝ | p.realMark t ∧ δ ≤ |t|}
  have hM : M.Finite := marks_fin p hδ
  have hYM : ∀ (s : Side), ∀ v > 0, f (realPt (s.sign * v)) ∈ range realPt → p.realMark (Y (s.sign * v)) → Y (s.sign * v) ∈ M := fun s v hv h1 h2 => by
    refine ⟨h2, hδ' s _ (fun e => (hne s v hv).2.1 ?_) ?_⟩
    · rw [hYr s v hv h1, e, N7_3Fin.realPt_zero]
    · rw [← hYr s v hv h1, ← hrun s v hv]; exact ⟨_, Ioo_subset_Icc_self (hmem s v hv), rfl⟩
  set S : Set ℝ := {y ∈ j | p.realMark (Y y)}
  have hSfin : S.Finite := by
    refine ((finite_singleton (0 : ℝ)).union (Set.Finite.of_finite_image (f := Y) (s := S \ {0}) (hM.subset ?_) ?_)).subset fun y hy =>
      (em (y = 0)).imp id fun h => ⟨hy, h⟩
    · rintro _ ⟨y, ⟨hy, h0⟩, rfl⟩
      obtain ⟨s, v, hv, rfl⟩ := hray y h0
      exact hYM s v hv ((hj s v hv).1 hy.1).self_of_nhds hy.2
    · rintro y ⟨hy, h0⟩ y' ⟨hy', h0'⟩ e
      obtain ⟨s, v, hv, rfl⟩ := hray y h0
      obtain ⟨s', v', hv', rfl⟩ := hray y' h0'
      refine hinj ?_
      rw [hYr s v hv ((hj s v hv).1 hy.1).self_of_nhds, hYr s' v' hv' ((hj s' v' hv').1 hy'.1).self_of_nhds, e]
  -- finitely many ends
  set J : Side → Set ℝ := fun s => (fun v => s.sign * v) ⁻¹' j ∩ Ioi 0 with hJ
  have hJo : ∀ s, IsOpen (J s) := fun s => (hjo.preimage (continuous_const.mul continuous_id)).inter isOpen_Ioi
  have hends : ∀ s, (ends (J s)).Finite := fun s => by
    have key : ∀ e ∈ ends (J s), 0 < e ∧ f (realPt (s.sign * e)) ∈ range realPt ∧ Y (s.sign * e) ∈ M := by
      rintro e ⟨he, heJ, a, ha, hae, hsub⟩
      have h1 : ∀ v ∈ Ioo a e, f (realPt (s.sign * v)) ∈ range realPt := fun v hv => ((hj s v (hsub hv).2).1 (hsub hv).1).self_of_nhds
      have h2 : f (realPt (s.sign * e)) ∈ range realPt := by
        refine (hreal s e he).1 ?_
        have h3 : coneProjection (f (realPt (s.sign * e))) = coneProjection ((Z s).run (φ s e)) := by rw [hrun s e he]
        have hc := (Lcl.arm_cont (Lcl.arm_of h s)).continuousAt (Icc_mem_nhds (hmem s e he).1 (hmem s e he).2)
        rw [h3]
        refine isClosed_frontier.mem_of_tendsto (b := 𝓝[<] e) ((hc.comp (f := φ s) ((Q s).cont.continuousAt (Ioi_mem_nhds he))).tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [Ioo_mem_nhdsLT hae] with v hv
        have hv0 : 0 < v := lt_of_le_of_lt ha hv.1
        show coneProjection ((Z s).run (φ s v)) ∈ _
        rw [hrun s v hv0]; exact (hreal s v hv0).2 (h1 v hv)
      refine ⟨he, h2, hYM s e he h2 ?_⟩
      refine (hR s _ (hmem s e he)).ends ((hck s e he).ends.1 ((ends_congr (hev s e he)).2 ⟨mem_of_superset (Ioo_mem_nhdsLT hae) h1, fun h3 => heJ ⟨?_, he⟩⟩)) _
        ((hrun s e he).trans (hYr s e he h2))
      refine (hj s e he).2 ?_
      rw [← nhdsNE_sup_pure, eventually_sup, eventually_pure, ← nhdsLT_sup_nhdsGT, eventually_sup]
      exact ⟨⟨mem_of_superset (Ioo_mem_nhdsLT hae) h1, h3⟩, h2⟩
    refine Set.Finite.of_finite_image (f := fun e => Y (s.sign * e)) (hM.subset ?_) fun e he e' he' hee => ?_
    · rintro _ ⟨e, he, rfl⟩; exact (key e he).2.2
    · obtain ⟨h1, h2, -⟩ := key e he
      obtain ⟨h1', h2', -⟩ := key e' he'
      have h3 := hinj ((hYr s e h1 h2).trans ((congrArg realPt hee).trans (hYr s e' h1' h2').symm))
      have := congrArg (fun x => s.sign * x) h3
      simpa only [sgn_sq] using this
  have hfr : (frontier j).Finite := by
    refine ((finite_singleton (0 : ℝ)).union (finite_iUnion fun s => (frontier_fin (hJo s) (hends s)).image fun v => s.sign * v)).subset fun x hx => ?_
    by_cases h0 : x = 0
    · exact Or.inl h0
    obtain ⟨s, v, hv, rfl⟩ := hray x h0
    have hs1 : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
    refine Or.inr (mem_iUnion.2 ⟨s, v, ⟨?_, hv⟩, rfl⟩)
    have h1 : v ∈ (fun v => s.sign * v) ⁻¹' frontier j := hx
    rw [show (fun v => s.sign * v) ⁻¹' frontier j = frontier ((fun v => s.sign * v) ⁻¹' j) from (Homeomorph.mulLeft₀ s.sign hs1).preimage_frontier j] at h1
    have h2 : frontier (J s) ∩ Ioi 0 = frontier ((fun v => s.sign * v) ⁻¹' j) ∩ Ioi 0 := frontier_inter_open_inter isOpen_Ioi
    exact (h2.symm.subset ⟨h1, hv⟩).1
  -- the data
  have hside : ∀ {s : Side} {y : ℝ}, y ∈ s.ray → y ∈ j → ∃ v > 0, y = s.sign * v ∧ f (realPt y) = realPt (Y y) := fun {s y} hy hyj => by
    have e : y = s.sign * (s.sign * y) := (sgn_sq s y).symm
    refine ⟨s.sign * y, hy, e, ?_⟩
    have := hYr s _ hy (((hj s _ hy).1 (e ▸ hyj)).self_of_nhds)
    rwa [← e] at this
  obtain ⟨b, b1, b2, b3, b4, b5, b6, b7, b8⟩ := data_of hp.1 hjo (fun y => p.coverHeight (Y y)) hfr hSfin (fun y hy h0 hyS => by
      obtain ⟨s, hs⟩ := N9_3Fin.sign_pos_or h0
      obtain ⟨v, hv, -, he⟩ := hside hs hy
      have hc : ContinuousAt Y y := Complex.continuous_re.continuousAt.comp
        (ContinuousAt.comp (g := value) (N59_2Fin.continuousAt_value' (by rw [he]; exact OnePoint.coe_ne_infty _)) hfc.continuousAt)
      exact (hc.eventually (cover_loc hp fun hm => hyS ⟨hy, hm⟩)).mono fun z hz => hz.1)
    fun s y hs hy hyS => by
      obtain ⟨v, hv, e, he⟩ := hside hs hy
      rw [e] at he hy hyS ⊢
      exact (hin s v hv hy _ he).2 fun hm => hyS ⟨hy, hm⟩
  obtain ⟨g1, g2⟩ := hτ b
  have harg : ∀ y ∈ j, (⟨f, τ, b⟩ : RoundCell).arg (y : ℂ) = 0 ∧ Tendsto (⟨f, τ, b⟩ : RoundCell).arg (𝓝[H] (y : ℂ)) (𝓝 0) := fun y hy => by
    obtain ⟨s, v, hv, rfl⟩ := hray y fun e => h0j (e ▸ hy)
    obtain ⟨k1, k2, -⟩ := g2 s v hv ((hj s v hv).1 hy)
    exact ⟨k1, k2⟩
  refine ⟨⟨f, τ, b⟩, hfit, g1, b1, b2, b3, b4, fun y hy t ht hm => b5 y hy ⟨hy, by rw [hYe ht]; exact hm⟩, fun y hy t _ => ?_, fun y hy t ht _ => ?_, b7, b8⟩
  · rw [(harg y hy).1]; exact (harg y hy).2
  · rw [(harg y hy).1, mul_zero, sub_zero]
    show b.value y = _
    rw [b6 y hy, hYe ht]

end IGBlueprint.Lib.N72_6Fin.Cel
