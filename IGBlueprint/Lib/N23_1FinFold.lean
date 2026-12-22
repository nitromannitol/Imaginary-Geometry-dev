import IGBlueprint.Lib.N23_1FrontierInjective
import IGBlueprint.Lib.N23_1CoverTip
import IGBlueprint.Lib.N23_1CoverBoundary

/-! Boundary identifications of the lifted inverse radial chart. Two
crossing identifications are impossible, and while the lifted strand is
simple, two different real accesses to one point enclose the access to a
lifted tip. No local structure of the boundary is used. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Bornology
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1

/-- The original circle and the drawn trace. -/
def traceSet (W : Angle) (s : ℝ≥0) : Set ℂ := circle ∪ radialTip W '' Icc 0 s

/-- Its lift to the logarithmic cover. -/
def liftSet (W : Angle) (s : ℝ≥0) : Set ℂ := {z | Complex.exp (Complex.I*z) ∈ traceSet W s}

theorem norm_exp_I_mul (z : ℂ) : ‖Complex.exp (Complex.I*z)‖ = Real.exp (-z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

theorem continuous_expI : Continuous (fun z : ℂ => Complex.exp (Complex.I*z)) :=
  Complex.continuous_exp.comp (continuous_const.mul continuous_id)

theorem exp_mem_D_iff {z : ℂ} : Complex.exp (Complex.I*z) ∈ D ↔ 0 < z.im := by
  rw [D,mem_ball_zero_iff,norm_exp_I_mul,Real.exp_lt_one_iff]
  exact neg_lt_zero

theorem exp_mem_closure_D_iff {z : ℂ} : Complex.exp (Complex.I*z) ∈ closure D ↔ 0 ≤ z.im := by
  rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff,norm_exp_I_mul,Real.exp_le_one_iff]
  exact neg_nonpos

theorem exp_mem_circle_iff {z : ℂ} : Complex.exp (Complex.I*z) ∈ circle ↔ z.im = 0 := by
  rw [circle,mem_sphere_zero_iff_norm,norm_exp_I_mul,Real.exp_eq_one_iff]
  exact neg_eq_zero

variable {W : Angle} {s : ℝ≥0}

theorem tip_mem_closure (hW : Continuous W) (hg : diskGenerated W s) : radialTip W s ∈ closure D :=
  RadSew.radialInv_mem_closure hW hg.1 (RadSew.mem_closure_D_cis _)

theorem traceSet_subset (hW : Continuous W) (hg : ∀ r ≤ s, diskGenerated W r) :
    traceSet W s ⊆ closure D := by
  rintro z (hz | ⟨r,hr,rfl⟩)
  · rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff,mem_sphere_zero_iff_norm.1 hz]
  · exact tip_mem_closure hW (hg r hr.2)

theorem isClosed_traceSet (hc : ContinuousOn (radialTip W) (Icc 0 s)) : IsClosed (traceSet W s) :=
  isClosed_sphere.union (isCompact_Icc.image_of_continuousOn hc).isClosed

theorem frontier_subset_traceSet (hg : diskGenerated W s)
    (hc : ContinuousOn (radialTip W) (Icc 0 s)) : frontier (radialDomain W s) ⊆ traceSet W s := by
  let K := radialTip W '' Icc 0 s
  have hKc : IsClosed K := (isCompact_Icc.image_of_continuousOn hc).isClosed
  have hU : radialDomain W s = connectedComponentIn (D \ K) 0 := hg.2.2.2.2.2
  intro z hz
  have h1 : z ∉ D \ K := by
    have h := InteractingSLE.frontier_connectedComponentIn_subset_compl (isOpen_ball.sdiff hKc : IsOpen (D \ K)) 0
    rw [hU] at hz
    exact h hz
  by_cases hzK : z ∈ K
  · exact Or.inr hzK
  · left
    have hzD : z ∉ D := fun h => h1 ⟨h,hzK⟩
    have hcl : z ∈ closure D := closure_mono (fun _ h => RadSew.radialDomain_subset_D h)
      (frontier_subset_closure hz)
    rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at hcl
    have hn : ¬ ‖z‖ < 1 := fun h => hzD (mem_ball_zero_iff.2 h)
    exact mem_sphere_zero_iff_norm.2 (le_antisymm hcl (not_lt.1 hn))

theorem traceSet_disjoint (hg : diskGenerated W s) : traceSet W s ⊆ (radialDomain W s)ᶜ := by
  intro z hz hzU
  rcases hz with hz | hz
  · have h := mem_ball_zero_iff.1 (RadSew.radialDomain_subset_D hzU)
    rw [mem_sphere_zero_iff_norm.1 hz] at h
    exact lt_irrefl _ h
  · have hU : radialDomain W s = connectedComponentIn (D \ radialTip W '' Icc 0 s) 0 := hg.2.2.2.2.2
    rw [hU] at hzU
    exact (connectedComponentIn_subset _ _ hzU).2 hz

/-- The lifted inverse is a bounded perturbation of the identity. -/
theorem exists_displacement (hW : Continuous W) (hg : diskGenerated W s) :
    ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖radialCoverInv W s z-z‖ ≤ C := by
  have hk : IsCompact (closure D) := by
    rw [D,closure_ball _ one_ne_zero]
    exact isCompact_closedBall _ _
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (radialCoverLog_spec hW hg).1
  refine ⟨C,fun z hz => ?_⟩
  unfold radialCoverInv
  rw [show z-Complex.I*radialCoverLog W s (Complex.exp (Complex.I*z))-z =
    -(Complex.I*radialCoverLog W s (Complex.exp (Complex.I*z))) by ring,norm_neg,norm_mul,Complex.norm_I,one_mul]
  exact hC _ (exp_mem_closure_D_iff.2 hz)

theorem real_mem_liftSet (hW : Continuous W) (hg : diskGenerated W s)
    (hc : ContinuousOn (radialTip W) (Icc 0 s)) (x : ℝ) : radialCoverInv W s x ∈ liftSet W s := by
  change Complex.exp (Complex.I*radialCoverInv W s x) ∈ traceSet W s
  rw [(radialCoverInv_spec hW hg).2.2.2.2.2.1 (x : ℂ) (by simp)]
  exact frontier_subset_traceSet hg hc (radialInv_circle_mem_frontier hW hg (exp_mem_circle_iff.2 (by simp)))

/-- The fold theorem for the actual lifted chart. -/
theorem fold {x y : ℝ} (hW : Continuous W) (hg : ∀ r ≤ s, diskGenerated W r)
    (hc : ContinuousOn (radialTip W) (Icc 0 s)) (hxy : x < y)
    (he : radialCoverInv W s x = radialCoverInv W s y) {Z : Set ℂ}
    (hZ : Z ⊆ liftSet W s \ {radialCoverInv W s x}) (hZc : IsPreconnected Z) :
    (∀ t ∈ Ioo x y, radialCoverInv W s t ∉ Z) ∨
      ((∀ t : ℝ, t ∉ Icc x y → radialCoverInv W s t ∉ Z) ∧ IsBounded Z) := by
  have hgs := hg s le_rfl
  have hspec := radialCoverInv_spec hW hgs
  let U : Set ℂ := (fun z => Complex.exp (Complex.I*z)) ⁻¹' radialDomain W s
  have hUo : IsOpen U := (RadGen.isOpen_radialDomain (RadSew.contW hW s)).preimage continuous_expI
  have hUH : U ⊆ QuantumZipper.H := fun z hz => exp_mem_D_iff.1 (RadSew.radialDomain_subset_D hz)
  obtain ⟨C,hC⟩ := exists_displacement hW hgs
  exact cover_fold hspec.1 hspec.2.1 (radialCoverInv_bijOn hW hgs) hspec.2.2.1 hUo hUH
    ((isClosed_traceSet hc).preimage continuous_expI)
    (fun z hz => exp_mem_closure_D_iff.1 (traceSet_subset hW hg hz))
    (fun z hz => frontier_subset_traceSet hgs hc (continuous_expI.frontier_preimage_subset _ hz))
    (fun z hz => traceSet_disjoint hgs hz)
    (cover_tendsto_infty_of_near fun z hz => hC z (le_of_lt hz)) hxy rfl he.symm hZ hZc

/-- Two crossing boundary identifications agree. -/
theorem crossing {a b c d : ℝ} (hW : Continuous W) (hg : ∀ r ≤ s, diskGenerated W r)
    (hc : ContinuousOn (radialTip W) (Icc 0 s)) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : radialCoverInv W s a = radialCoverInv W s c)
    (h2 : radialCoverInv W s b = radialCoverInv W s d) :
    radialCoverInv W s a = radialCoverInv W s b := by
  by_contra hne
  have hgs := hg s le_rfl
  rcases fold hW hg hc (hab.trans hbc) h1 (Z := {radialCoverInv W s b})
    (singleton_subset_iff.2 ⟨real_mem_liftSet hW hgs hc b,fun h => hne h.symm⟩) isPreconnected_singleton with h | h
  · exact h b ⟨hab,hbc⟩ rfl
  · exact h.1 d (fun hd => (not_lt_of_ge hd.2) hcd) h2.symm

/-- Two real accesses to one point are closer than one turn. -/
theorem dist_lt_turn {x y : ℝ} (hW : Continuous W) (hg : ∀ r ≤ s, diskGenerated W r)
    (hc : ContinuousOn (radialTip W) (Icc 0 s))
    (he : radialCoverInv W s x = radialCoverInv W s y) : |x-y| < 2*π := by
  have hdeck (z : ℝ) : radialCoverInv W s ((z+2*π : ℝ) : ℂ) = radialCoverInv W s z+2*π := by
    have h := (radialCoverInv_spec hW (hg s le_rfl)).2.2.2.2.2.2 (z : ℂ) 1
    simpa using h
  have hne (z : ℂ) : z ≠ z+2*π := by
    intro h
    have h' : (2*π : ℂ) = 0 := by linear_combination -h
    have h2 : (2*π : ℝ) = 0 := by exact_mod_cast h'
    linarith [Real.pi_pos]
  have key (x y : ℝ) (he : radialCoverInv W s x = radialCoverInv W s y) : y-x < 2*π := by
    by_contra! hge
    rcases hge.lt_or_eq with hlt | heq
    · have h := crossing hW hg hc (show x < x+2*π by linarith [Real.pi_pos]) (show x+2*π < y by linarith)
        (show y < y+2*π by linarith [Real.pi_pos]) he (by rw [hdeck,hdeck,he])
      rw [hdeck] at h
      exact hne _ h
    · have hy : y = x+2*π := by linarith
      rw [hy,hdeck] at he
      exact hne _ he
  have h1 := key x y he
  have h2 := key y x he.symm
  exact abs_lt.2 ⟨by linarith,by linarith⟩

/-- A real point other than `q` can be joined to infinity on the real line
without passing `q`. -/
theorem exists_real_ray (p : ℝ) {q : ℂ} (hpq : (p : ℂ) ≠ q) :
    ∃ Z : Set ℂ, IsPreconnected Z ∧ ¬ IsBounded Z ∧ Z ⊆ {z | z.im = 0} \ {q} ∧ (p : ℂ) ∈ Z := by
  have hub (S : Set ℝ) (hS : ¬ IsBounded S) : ¬ IsBounded (Complex.ofReal '' S) := by
    intro h
    have h' := Complex.reCLM.lipschitzWith.isBounded_image h
    apply hS
    rwa [image_image,show (fun x : ℝ => Complex.reCLM (x : ℂ)) = id from rfl,image_id] at h'
  rcases le_total q.re p with h | h
  · refine ⟨Complex.ofReal '' Ici p,isPreconnected_Ici.image _ Complex.continuous_ofReal.continuousOn,
      hub _ (fun hb => not_bddAbove_Ici p hb.bddAbove),?_,⟨p,self_mem_Ici,rfl⟩⟩
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨Complex.ofReal_im a,fun hq => hpq ?_⟩
    have hq' : (a : ℂ) = q := hq
    have : a = p := le_antisymm (by rw [←hq',Complex.ofReal_re] at h; exact h) ha
    rwa [this] at hq'
  · refine ⟨Complex.ofReal '' Iic p,isPreconnected_Iic.image _ Complex.continuous_ofReal.continuousOn,
      hub _ (fun hb => not_bddBelow_Iic p hb.bddBelow),?_,⟨p,self_mem_Iic,rfl⟩⟩
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨Complex.ofReal_im a,fun hq => hpq ?_⟩
    have hq' : (a : ℂ) = q := hq
    have : a = p := le_antisymm ha (by rw [←hq',Complex.ofReal_re] at h; exact h)
    rwa [this] at hq'

theorem coverTip_add_mem {r : ℝ≥0} (hW : Continuous W) (hg : ∀ r ≤ s, diskGenerated W r) (hr : r ≤ s)
    (j : ℤ) : radialCoverTip W r+2*π*j ∈ liftSet W s := by
  change Complex.exp (Complex.I*(radialCoverTip W r+2*π*j)) ∈ traceSet W s
  rw [show Complex.I*(radialCoverTip W r+2*π*j) = Complex.I*radialCoverTip W r+(j : ℂ)*(2*π*Complex.I) by ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one,radialCoverTip_exp hW (hg r hr)]
  exact Or.inr ⟨r,⟨bot_le,hr⟩,rfl⟩

/-- While the lifted strand is simple, two different real accesses to one
point have the access to a lifted tip strictly between them. -/
theorem tip_between {x y : ℝ} (hW : Continuous W) (hg : ∀ r ≤ s, diskGenerated W r)
    (hc : ContinuousOn (radialTip W) (Icc 0 s)) (hlc : ContinuousOn (radialCoverTip W) (Icc 0 s))
    (hli : InjOn (radialCoverTip W) (Icc 0 s)) (hxy : x < y)
    (he : radialCoverInv W s x = radialCoverInv W s y) : ∃ j : ℤ, W s+2*π*j ∈ Ioo x y := by
  have hgs := hg s le_rfl
  have hspec := radialCoverInv_spec hW hgs
  set q := radialCoverInv W s x with hq
  have hnconst := QuantumZipper.CA.Car.not_forall_eq_const_Ioo hspec.2.1 (radialCoverInv_bijOn hW hgs).injOn
    (fun _ _ => rfl) hspec.1 hxy q
  push Not at hnconst
  obtain ⟨t,ht,htq⟩ := hnconst
  have hunb (Z : Set ℂ) (hZ : Z ⊆ liftSet W s \ {q}) (hZc : IsPreconnected Z) (hZu : ¬ IsBounded Z)
      (htZ : radialCoverInv W s t ∈ Z) : False := by
    rcases fold hW hg hc hxy he hZ hZc with h | h
    · exact h t ht htZ
    · exact hZu h.2
  have hreal : {z : ℂ | z.im = 0} ⊆ liftSet W s := fun z hz => Or.inl (exp_mem_circle_iff.2 hz)
  have htE : radialCoverInv W s t ∈ liftSet W s := real_mem_liftSet hW hgs hc t
  rcases htE with htE | ⟨r,hr,htr⟩
  · have him := exp_mem_circle_iff.1 htE
    have hre : radialCoverInv W s t = ((radialCoverInv W s t).re : ℂ) :=
      Complex.ext (by simp) (by simpa using him)
    obtain ⟨Z,hZc,hZu,hZ,hpZ⟩ := exists_real_ray (radialCoverInv W s t).re (q := q) (by rw [←hre]; exact htq)
    exact (hunb Z (fun z hz => ⟨hreal (hZ hz).1,(hZ hz).2⟩) hZc hZu (by rw [hre]; exact hpZ)).elim
  · rw [←radialCoverTip_exp hW (hg r hr.2)] at htr
    obtain ⟨j,hj⟩ := deck_eq_of_cover_exp_eq htr.symm
    let γ : ℝ≥0 → ℂ := fun v => radialCoverTip W v+2*π*j
    have hγc : ContinuousOn γ (Icc 0 s) := hlc.add continuousOn_const
    have hγi : InjOn γ (Icc 0 s) := fun a ha b hb h => hli ha hb (add_right_cancel h)
    have hγE : ∀ v ≤ s, γ v ∈ liftSet W s := fun v hv => coverTip_add_mem hW hg hv j
    have hγt : radialCoverInv W s t = γ r := hj
    by_cases hqγ : q ∈ γ '' Icc 0 r
    · obtain ⟨v,hv,hvq⟩ := hqγ
      have hvr : v < r := lt_of_le_of_ne hv.2 (fun h => htq (by rw [hγt,←hvq,h]))
      let Z := γ '' Ioc v s
      have hZ : Z ⊆ liftSet W s \ {q} := by
        rintro _ ⟨a,ha,rfl⟩
        refine ⟨hγE a ha.2,fun h => ha.1.ne' (hγi ⟨bot_le,ha.2⟩ ⟨bot_le,hvr.le.trans hr.2⟩ (Eq.trans h hvq.symm))⟩
      have hZc : IsPreconnected Z := isPreconnected_Ioc.image _ (hγc.mono fun a ha => ⟨bot_le,ha.2⟩)
      rcases fold hW hg hc hxy he hZ hZc with h | h
      · exact (h t ht (by rw [hγt]; exact ⟨r,⟨hvr,hr.2⟩,rfl⟩)).elim
      · have htip : radialCoverInv W s ((W s+2*π*j : ℝ) : ℂ) = γ s := by
          have h := hspec.2.2.2.2.2.2 (W s : ℂ) j
          push_cast
          exact h
        have hmem : γ s ∈ Z := ⟨s,⟨hvr.trans_le hr.2,le_rfl⟩,rfl⟩
        have hI : W s+2*π*j ∈ Icc x y := by
          by_contra hn
          exact h.1 _ hn (by rw [htip]; exact hmem)
        have hne : γ s ≠ q := (hZ hmem).2
        refine ⟨j,lt_of_le_of_ne hI.1 (fun h => hne ?_),lt_of_le_of_ne hI.2 (fun h => hne ?_)⟩
        · rw [←htip,←h]
        · rw [←htip,h,←he]
    · have h0 : γ 0 = ((W 0+2*π*j : ℝ) : ℂ) := by
        change radialCoverTip W 0+2*π*j = _
        rw [radialCoverTip_zero hW (hg 0 bot_le)]
        push_cast
        ring
      have h0q : ((W 0+2*π*j : ℝ) : ℂ) ≠ q := fun h => hqγ ⟨0,⟨le_rfl,bot_le⟩,h0.trans h⟩
      obtain ⟨Z,hZc,hZu,hZ,hpZ⟩ := exists_real_ray _ h0q
      have hA : IsPreconnected (γ '' Icc 0 r) := isPreconnected_Icc.image _ (hγc.mono (Icc_subset_Icc_right hr.2))
      refine (hunb (Z ∪ γ '' Icc 0 r) ?_ (IsPreconnected.union _ hpZ ⟨0,⟨le_rfl,bot_le⟩,h0⟩ hZc hA)
        (fun h => hZu (h.subset subset_union_left)) (Or.inr (by rw [hγt]; exact ⟨r,⟨bot_le,le_rfl⟩,rfl⟩))).elim
      rintro z (hz | ⟨a,ha,rfl⟩)
      · exact ⟨hreal (hZ hz).1,(hZ hz).2⟩
      · exact ⟨hγE a (ha.2.trans hr.2),fun h => hqγ ⟨a,ha,h⟩⟩

end IGBlueprint.Lib.N23_1Fin
