import IGBlueprint.Lib.G19Edge
import IGBlueprint.Lib.G19Access
import IGBlueprint.Lib.G19Disk
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.CompactExits

/-!
Imaginary Geometry IV, node G19, unbounded components: a conformal map of the half plane onto a
component of the complement of finitely many transient lines extends across all but countably many
boundary points to the edge of one of the lines. The one sided accesses of the lines are an
assumption here.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.G19

open IGBlueprint

set_option quotPrecheck false in
local notation "U" => {z : ℂ | 0 < z.im}

theorem isOpen_circular {O : Set ℂ} (hO : circularDomain O) : IsOpen O := by
  obtain ⟨l, a, s, -, -, hOeq⟩ := hO
  rw [hOeq]
  exact isOpen_ball.sdiff (isClosed_iUnion_of_finite fun i => isClosed_closedBall)

theorem openTrace_part_subset (c : Curve) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    (c.part s t).openTrace ⊆ c.trace := by
  have hrun : ContinuousOn c.run unitInterval := by
    rw [continuousOn_iff_continuous_restrict]
    have e : unitInterval.restrict c.run = fun u => c.rep u := by
      funext u
      show c.run u.1 = c.rep u
      unfold Curve.run
      rw [dif_pos u.2]
    exact c.rep.continuous.congr fun u => (congrFun e u).symm
  have hmap : MapsTo (fun u : ℝ => s + (t - s) * u) unitInterval unitInterval := by
    intro u hu
    have h1 : 0 ≤ (t - s) * u := mul_nonneg (by linarith) hu.1
    have h2 : (t - s) * u ≤ t - s := mul_le_of_le_one_right (by linarith) hu.2
    exact ⟨by linarith, by linarith⟩
  have hc : ContinuousOn (fun u => c.run (s + (t - s) * u)) unitInterval :=
    hrun.comp (Continuous.continuousOn (by fun_prop)) hmap
  have htr : (c.part s t).trace = (fun u => c.run (s + (t - s) * u)) '' unitInterval :=
    N30_2Trace.trace_ofFun hc
  have h1 : (c.part s t).openTrace ⊆ (c.part s t).trace := image_mono Ioo_subset_Icc_self
  refine h1.trans ?_
  rw [htr]
  rintro _ ⟨u, hu, rfl⟩
  exact mem_image_of_mem _ (hmap hu)

/-- The closure of a component of an open set adds no point of the set. -/
theorem mem_component_of_closure {W : Set ℂ} (hW : IsOpen W) {z0 p : ℂ} (hp : p ∈ W)
    (hcl : p ∈ closure (connectedComponentIn W z0)) : p ∈ connectedComponentIn W z0 := by
  have hWp : IsOpen (connectedComponentIn W p) := hW.connectedComponentIn
  obtain ⟨q, hqp, hq0⟩ := mem_closure_iff.1 hcl _ hWp (mem_connectedComponentIn hp)
  have h1 := connectedComponentIn_eq hq0
  have h2 := connectedComponentIn_eq hqp
  rw [h1, ← h2]
  exact mem_connectedComponentIn hp

variable {n : ℕ} {z : Fin n → ℂ} {η : Fin n → ℝ → ℂ} {c : Fin n → ℚ → Curve} {f : ℂ → ℂ} {z0 : ℂ}

theorem bank_core (hc : ∀ i, Continuous (η i)) (h0 : ∀ i, Tendsto (η i) atBot (𝓝 0))
    (hinf : ∀ i, Tendsto (η i) atTop (Bornology.cobounded ℂ))
    {L : Set ℂ} (hL : L = ⋃ i, (· + z i) '' insert 0 (range (η i))) (hLc : IsClosed L)
    (hct : ∀ i T, (c i T).finiteTrace = (· + z i) '' insert 0 (η i '' Iic (T : ℝ)))
    (hcpt : ∀ i T, IsCompact ((· + z i) '' insert 0 (η i '' Iic (T : ℝ))))
    (hacc : ∀ T : Fin n → ℚ, ∀ W : Window, insideCompactly W ⊤ → smoothBoundary W →
      (⋃ i, (· + z i) '' insert 0 (η i '' Iic (T i : ℝ))) ⊆ points W → ∀ A,
      IsComp (points W \ ⋃ i, (· + z i) '' insert 0 (η i '' Iic (T i : ℝ))) A →
      finiteExceptions (fun j => c j (T j)) W A)
    (hfd : DifferentiableOn ℂ f U) (hfi : InjOn f U) (hfim : f '' U = connectedComponentIn Lᶜ z0)
    {E0 : Set ℝ} (hE0 : E0.Countable)
    (hlim : ∀ x ∉ E0, ∃ w : ℂ, Tendsto f (𝓝[U] (x : ℂ)) (𝓝 w)) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ v ∉ E, ∃ i, ∃ T : ℚ, ∃ g : ℂ → ℂ, ∃ R > (0 : ℝ),
      ContinuousOn g (closure (halfDisk R)) ∧ InjOn g (closure (halfDisk R)) ∧
      DifferentiableOn ℂ g (halfDisk R) ∧ (∀ w ∈ halfDisk R, g w = f (w + v)) ∧
      ∀ y ∈ Ioo (-R) R, g y - z i ∈ insert 0 (η i '' Iic (T : ℝ)) := by
  set V : Set ℂ := connectedComponentIn Lᶜ z0 with hV
  have hVL : V ⊆ Lᶜ := connectedComponentIn_subset _ _
  have hUo : IsOpen U := isOpen_upper
  have hfV : ∀ w ∈ U, f w ∈ V := fun w hw => hfim ▸ mem_image_of_mem f hw
  have hML : ∀ i T, (· + z i) '' insert 0 (η i '' Iic (T : ℝ)) ⊆ L := by
    intro i T
    rw [hL]
    exact subset_iUnion_of_subset i (image_mono (insert_subset_insert (image_subset_range _ _)))
  have hsh : ∀ (u : ℝ) (δ : ℝ), ∀ w ∈ halfDisk δ, w + (u:ℂ) ∈ U := by
    intro u δ w hw
    have h1 : 0 < w.im := hw.1
    show 0 < (w + (u:ℂ)).im
    simpa using h1
  set G : Set ℝ := {u | ∃ ρ : ℕ, ∃ δ > (0:ℝ), ∀ w ∈ halfDisk δ, ‖f (w + u)‖ < ρ} with hG
  have hGE : Gᶜ ⊆ E0 := by
    intro u hu
    by_contra hu0
    apply hu
    obtain ⟨p, hp⟩ := hlim u hu0
    have h1 : ∀ᶠ w in 𝓝[U] (u:ℂ), ‖f w‖ < ‖p‖ + 1 := hp.norm.eventually_lt_const (by linarith)
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1 h1
    obtain ⟨ρ, hρ⟩ := exists_nat_gt (‖p‖ + 1)
    refine ⟨ρ, δ, hδ, fun w hw => ?_⟩
    have h2 : w + (u:ℂ) ∈ ball (u:ℂ) δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
      exact mem_ball_zero_iff.1 hw.2
    have h3 : ‖f (w + u)‖ < ‖p‖ + 1 := hb ⟨h2, hsh u δ w hw⟩
    exact h3.trans hρ
  have loc : ∀ u ∈ G, ∃ r > (0:ℝ), ∃ X : Set ℝ, X.Countable ∧ ∀ t : ℝ, |t| < r → t ∉ X →
      ∃ i, ∃ T : ℚ, ∃ g : ℂ → ℂ, ∃ R > (0 : ℝ),
        ContinuousOn g (closure (halfDisk R)) ∧ InjOn g (closure (halfDisk R)) ∧
        DifferentiableOn ℂ g (halfDisk R) ∧ (∀ w ∈ halfDisk R, g w = f (w + ((u + t : ℝ) : ℂ))) ∧
        ∀ y ∈ Ioo (-R) R, g y - z i ∈ insert 0 (η i '' Iic (T : ℝ)) := by
    rintro u ⟨ρ, δ, hδ, hbd⟩
    have htail : ∀ i, ∃ T : ℚ, ∀ s : ℝ, (T:ℝ) < s → (ρ:ℝ) + 1 < ‖η i s + z i‖ := by
      intro i
      have h1 : ∀ᶠ s in atTop, (ρ:ℝ) + 2 + ‖z i‖ ≤ ‖η i s‖ :=
        (tendsto_norm_cobounded_atTop.comp (hinf i)).eventually_ge_atTop _
      obtain ⟨S, hS⟩ := eventually_atTop.1 h1
      obtain ⟨T, hT⟩ := exists_rat_gt S
      refine ⟨T, fun s hs => ?_⟩
      have h2 := hS s (hT.trans hs).le
      have h3 := norm_sub_le (η i s + z i) (z i)
      rw [add_sub_cancel_right] at h3
      linarith
    choose T hT using htail
    set K : Set ℂ := ⋃ i, (· + z i) '' insert 0 (η i '' Iic (T i : ℝ)) with hK
    have hKc : IsCompact K := isCompact_iUnion fun i => hcpt i (T i)
    have hKL : K ⊆ L := iUnion_subset fun i => hML i (T i)
    have hLK : ∀ p ∈ L, ‖p‖ ≤ ρ + 1 → p ∈ K := by
      intro p hp hpn
      rw [hL] at hp
      obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hp
      refine mem_iUnion.2 ⟨i, q, ?_, rfl⟩
      rcases mem_insert_iff.1 hq with h | ⟨s, rfl⟩
      · exact mem_insert_iff.2 (Or.inl h)
      refine mem_insert_of_mem _ ⟨s, show s ≤ (T i : ℝ) from not_lt.1 fun hs => ?_, rfl⟩
      exact absurd (hT i s hs) (not_lt.2 hpn)
    obtain ⟨M, hM⟩ := hKc.isBounded.subset_ball 0
    obtain ⟨N, hN⟩ := exists_nat_gt (max M ((ρ:ℝ) + 1))
    have hNρ : (ρ:ℝ) + 1 < N := (le_max_right _ _).trans_lt hN
    have hNpos : (0:ℝ) < N := by
      have : (0:ℝ) ≤ ρ := Nat.cast_nonneg _
      linarith
    set W : Window := ⟨ball (0:ℂ) N, isOpen_ball⟩ with hW
    have hWp : points W = ball (0:ℂ) N := rfl
    have hKW : K ⊆ points W :=
      hM.trans (ball_subset_ball ((le_max_left _ _).trans hN.le))
    have hWc : insideCompactly W ⊤ :=
      ⟨(isCompact_closedBall (0:ℂ) N).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
        subset_univ _⟩
    have hWs : smoothBoundary W := by
      refine ⟨1, fun _ => circleMap 0 N, ?_, fun i j h => absurd (Subsingleton.elim i j) h,
        fun _ => ⟨contDiff_circleMap _ _, periodic_circleMap _ _,
          fun t => deriv_circleMap_ne_zero hNpos.ne', ?_⟩⟩
      · rw [iUnion_const, range_circleMap, abs_of_pos hNpos, hWp, frontier_ball _ hNpos.ne']
      · intro a ha b hb hab
        have h1 : exp ((a:ℂ) * I) = exp ((b:ℂ) * I) := by
          simp only [circleMap, zero_add] at hab
          exact mul_left_cancel₀ (ofReal_ne_zero.2 hNpos.ne') hab
        obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h1
        have h2 : a = b + k * (2 * π) := by
          have := congrArg Complex.im hk
          simpa using this
        have hab' : |a - b| < 2 * π := by
          have e : fullTurn = 2 * π := rfl
          rw [e] at ha hb
          rw [abs_lt]
          constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
        have h3 : |(k:ℝ)| < 1 := by
          rw [h2, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hab'
          exact (mul_lt_iff_lt_one_left Real.two_pi_pos).1 hab'
        have h4 : k = 0 := by
          have : |k| < 1 := by exact_mod_cast h3
          exact Int.abs_lt_one_iff.1 this
        rw [h2, h4]
        simp
    -- the component of the disc which contains the image of the half disc
    set S0 : Set ℂ := (fun w => f (w + u)) '' halfDisk δ with hS0
    have hw0 : (((δ/2 : ℝ)) : ℂ) * I ∈ halfDisk δ := by
      refine ⟨?_, ?_⟩
      · show 0 < (((δ/2 : ℝ) : ℂ) * I).im
        simp
        linarith
      · rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
        linarith
    have hdd : DifferentiableOn ℂ (fun w => f (w + u)) (halfDisk δ) := fun w hw =>
      ((hfd.differentiableAt (hUo.mem_nhds (hsh u δ w hw))).comp w
        (differentiableAt_id.add_const _)).differentiableWithinAt
    have hS0p : IsPreconnected S0 :=
      (convex_halfDisk δ).isPreconnected.image _ hdd.continuousOn
    have hS0s : S0 ⊆ points W \ K := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨?_, fun h => hVL (hfV _ (hsh u δ w hw)) (hKL h)⟩
      rw [hWp, mem_ball_zero_iff]
      have := hbd w hw
      linarith
    set A : Set ℂ := connectedComponentIn (points W \ K) (f ((((δ/2 : ℝ)) : ℂ) * I + u)) with hA
    have hS0A : S0 ⊆ A := hS0p.subset_connectedComponentIn (mem_image_of_mem _ hw0) hS0s
    have hAs : A ⊆ points W \ K := connectedComponentIn_subset _ _
    obtain ⟨O, F, hO, hE, hfin⟩ := hacc T W hWc hWs hKW A
      ⟨_, hS0s (mem_image_of_mem _ hw0), rfl⟩
    have hOo := isOpen_circular hO
    obtain ⟨had, hab, hac⟩ := plane_chart (R := N) hOo hE
      (hAs.trans (diff_subset.trans ball_subset_closedBall))
    set fA : ℂ → ℂ := localCoord F with hfA
    set φ := QuantumZipper.CA.univalentOPH hOo had hab.injOn with hφ
    have hφt : φ.target = A := hab.image_eq
    set g : ℂ → ℂ := fun w => φ.symm (f (w + u)) with hg
    have hgA : ∀ w ∈ halfDisk δ, f (w + u) ∈ A := fun w hw => hS0A (mem_image_of_mem _ hw)
    have hgO : MapsTo g (halfDisk δ) O := fun w hw =>
      φ.map_target (show f (w + u) ∈ φ.target by rw [hφt]; exact hgA w hw)
    have hfg : ∀ w ∈ halfDisk δ, fA (g w) = f (w + u) := fun w hw =>
      φ.right_inv (show f (w + u) ∈ φ.target by rw [hφt]; exact hgA w hw)
    have hgd : DifferentiableOn ℂ g (halfDisk δ) :=
      (QuantumZipper.CA.differentiableOn_univalentOPH_symm hOo had hab.injOn).comp hdd
        fun w hw => show f (w + u) ∈ φ.target by rw [hφt]; exact hgA w hw
    have hgi : InjOn g (halfDisk δ) := by
      intro w hw w' hw' h
      have h1 : f (w + u) = f (w' + u) := by rw [← hfg w hw, ← hfg w' hw', h]
      exact add_right_cancel (hfi (hsh u δ w hw) (hsh u δ w' hw') h1)
    have hgb : ∀ y ∈ Ioo (-δ) δ, ∀ K' : Set ℂ, IsCompact K' → K' ⊆ O →
        ∀ᶠ w in 𝓝[halfDisk δ] (y : ℂ), g w ∉ K' := by
      intro y _ K' hK' hK'O
      by_contra hcon
      set l : Filter ℂ := 𝓝[halfDisk δ] (y : ℂ) ⊓ 𝓟 {w | g w ∈ K'} with hl
      haveI : l.NeBot := by
        rw [hl, inf_principal_neBot_iff]
        intro s hs
        obtain ⟨w, hw1, hw2⟩ := ((not_eventually.1 hcon).and_eventually hs).exists
        exact ⟨w, hw2, not_not.1 hw1⟩
      have hK'' : IsCompact (fA '' K') :=
        hK'.image_of_continuousOn (hac.mono (hK'O.trans subset_closure))
      have hmem : ∀ᶠ w in l, w ∈ halfDisk δ ∧ g w ∈ K' := by
        refine (eventually_inf_principal.2 ?_)
        filter_upwards [self_mem_nhdsWithin] with w hw h using ⟨hw, h⟩
      have hle : Filter.map (fun w => f (w + u)) l ≤ 𝓟 (fA '' K') := by
        rw [le_principal_iff, mem_map]
        filter_upwards [hmem] with w hw
        exact ⟨g w, hw.2, hfg w hw.1⟩
      obtain ⟨p, hpK, hp⟩ := hK'' hle
      obtain ⟨𝒰, h𝒰, htd⟩ := mapClusterPt_iff_ultrafilter.1 (show MapClusterPt p l _ from hp)
      have hpA : p ∈ A := by
        obtain ⟨q, hq, rfl⟩ := hpK
        exact hab.mapsTo (hK'O hq)
      have hpn : ‖p‖ ≤ ρ := by
        refine le_of_tendsto htd.norm ?_
        filter_upwards [h𝒰 hmem] with w hw using (hbd w hw.1).le
      have hpcl : p ∈ closure V :=
        mem_closure_of_tendsto htd (by
          filter_upwards [h𝒰 hmem] with w hw using hfV _ (hsh u δ w hw.1))
      have hwy : Tendsto (fun w : ℂ => w + u) 𝒰 (𝓝 ((y:ℂ) + u)) :=
        ((continuous_id.add continuous_const).tendsto _).mono_left
          (h𝒰.trans (inf_le_left.trans nhdsWithin_le_nhds))
      by_cases hpV : p ∈ V
      · rw [← hfim] at hpV
        obtain ⟨w1, hw1, he⟩ := hpV
        set ψ := QuantumZipper.CA.univalentOPH hUo hfd hfi with hψ
        have h3 : ContinuousAt ψ.symm p := by
          rw [← he]
          exact ((QuantumZipper.CA.differentiableOn_univalentOPH_symm hUo hfd hfi).differentiableAt
            (ψ.open_target.mem_nhds (mem_image_of_mem f hw1))).continuousAt
        have h4 : Tendsto (fun w => ψ.symm (f (w + u))) 𝒰 (𝓝 w1) := by
          have := h3.tendsto.comp htd
          rwa [← he, QuantumZipper.CA.univalentOPH_symm_apply_apply hUo hfd hfi hw1] at this
        have h5 : Tendsto (fun w : ℂ => w + u) 𝒰 (𝓝 w1) := by
          refine h4.congr' ?_
          filter_upwards [h𝒰 hmem] with w hw
          exact QuantumZipper.CA.univalentOPH_symm_apply_apply hUo hfd hfi (hsh u δ w hw.1)
        have h6 := tendsto_nhds_unique hwy h5
        have h7 : 0 < w1.im := hw1
        rw [← h6] at h7
        simp at h7
      · have hpL : p ∈ L := by
          by_contra h
          exact hpV (mem_component_of_closure hLc.isOpen_compl h hpcl)
        exact (hAs hpA).2 (hLK p hpL (by linarith))
    obtain ⟨r, hr, hrδ, gb, hgbd, hgbi, hgbe, hgbf⟩ := edge_ext hO hδ hgd hgi hgO hgb
    set Xf : Set ℂ := {x ∈ frontier O | fA x ∉ frontier (points W) ∧
      ¬∃ i, oneSidedAccess (c i (T i)) A O fA x} with hXf
    have hXfin : Xf.Finite := hfin
    set X : Set ℝ := {t : ℝ | |t| < r ∧ gb t ∈ Xf} with hX
    have htb : ∀ t : ℝ, |t| < r → (t:ℂ) ∈ ball (0:ℂ) r := fun t ht => by
      rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have hXc : X.Finite := by
      refine Set.Finite.of_finite_image (f := fun t : ℝ => gb t) (hXfin.subset ?_) ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact ht.2
      · intro a ha b hb h
        exact ofReal_injective (hgbi (htb a ha.1) (htb b hb.1) h)
    refine ⟨r, hr, X, hXc.countable, fun t ht htX => ?_⟩
    set v : ℝ := u + t with hv
    set x : ℂ := gb t with hx
    have hxf : x ∈ frontier O := hgbf t ht
    have hrsub : halfDisk r ⊆ halfDisk δ := fun w hw => ⟨hw.1, ball_subset_ball hrδ hw.2⟩
    have hne : (𝓝[halfDisk r] (t:ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
      intro ε hε
      set s : ℝ := min (ε/2) ((r - |t|)/2) with hs
      have hs0 : 0 < s := lt_min (by linarith) (by linarith)
      have hn : ‖(s:ℂ) * I‖ = s := by
        rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
      refine ⟨t + s * I, ⟨?_, ?_⟩, ?_⟩
      · show 0 < ((t:ℂ) + s * I).im
        simpa using hs0
      · rw [mem_ball_zero_iff]
        refine (norm_add_le _ _).trans_lt ?_
        rw [hn, Complex.norm_real, Real.norm_eq_abs]
        have := min_le_right (ε/2) ((r - |t|)/2)
        linarith
      · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hn]
        have := min_le_left (ε/2) ((r - |t|)/2)
        linarith
    have hgbx : Tendsto g (𝓝[halfDisk r] (t:ℂ)) (𝓝[O] x) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 : Tendsto gb (𝓝[halfDisk r] (t:ℂ)) (𝓝 x) :=
          (hgbd.differentiableAt (isOpen_ball.mem_nhds (htb t ht))).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw using hgbe hw
      · filter_upwards [self_mem_nhdsWithin] with w hw using hgO (hrsub hw)
    have hxc : x ∈ closure O := frontier_subset_closure hxf
    have hflim : Tendsto (fun w => f (w + u)) (𝓝[halfDisk r] (t:ℂ)) (𝓝 (fA x)) := by
      have h1 : Tendsto fA (𝓝[O] x) (𝓝 (fA x)) :=
        (hac x hxc).mono_left (nhdsWithin_mono _ subset_closure)
      refine (h1.comp hgbx).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using hfg w (hrsub hw)
    have hpn : ‖fA x‖ ≤ ρ := by
      refine le_of_tendsto hflim.norm ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (hbd w (hrsub hw)).le
    have hnf : fA x ∉ frontier (points W) := by
      rw [hWp, frontier_ball _ hNpos.ne', mem_sphere_zero_iff_norm]
      intro h
      linarith
    have hacx : ∃ i, oneSidedAccess (c i (T i)) A O fA x := by
      by_contra h
      exact htX ⟨ht, hxf, hnf, h⟩
    obtain ⟨i, F0, s1, t1, hs1, hst, ht1, -, hF00, hF0r, hF0A, hF0ev⟩ := hacx
    set p : ℂ := fA x with hp
    have htr : F0 '' (Complex.ofReal '' Ioo (-1) 1) ⊆
        (· + z i) '' insert 0 (η i '' Iic (T i : ℝ)) := by
      rw [hF0r, ← hct i (T i)]
      exact preimage_mono (openTrace_part_subset _ hs1 hst ht1)
    -- shrink the access into the component
    obtain ⟨ε, hε0, hε1, hεb⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ q ∈ ball (0:ℂ) ε, dist (F0 q) p < 1 := by
      have h1 : ∀ᶠ q in 𝓝 (0:ℂ), dist (F0 q) p < 1 := by
        have := (F0.continuous.tendsto 0).eventually (ball_mem_nhds (F0 0) one_pos)
        rwa [hF00] at this
      obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
      exact ⟨min ε 1, lt_min hε one_pos, min_le_right _ _,
        fun q hq => hb q (ball_subset_ball (min_le_left _ _) hq)⟩
    set S1 : Set ℂ := F0 '' (IGBlueprint.H ∩ ball 0 ε) with hS1
    have hS1A : S1 ⊆ A := by
      refine (image_mono ?_).trans hF0A
      exact inter_subset_inter_right _ (ball_subset_ball hε1)
    have hS1L : S1 ⊆ Lᶜ := by
      intro q hq hqL
      refine (hAs (hS1A hq)).2 (hLK q hqL ?_)
      obtain ⟨q', hq', rfl⟩ := hq
      have h1 := hεb q' hq'.2
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_norm_le (F0 q') p
      linarith
    have hS1p : IsPreconnected S1 :=
      (convex_upper.inter (convex_ball _ _)).isPreconnected.image _ F0.continuous.continuousOn
    have hev0 : ∀ᶠ w in 𝓝[halfDisk r] (t:ℂ), f (w + u) ∈ S1 := by
      have h1 : ∀ᶠ w in 𝓝[halfDisk r] (t:ℂ), f (w + u) ∈ F0 '' (IGBlueprint.H ∩ IGBlueprint.D) := by
        filter_upwards [hgbx.eventually hF0ev, self_mem_nhdsWithin] with w h2 hw
        rwa [hfg w (hrsub hw)] at h2
      have h3 : Tendsto (fun w => F0.symm (f (w + u))) (𝓝[halfDisk r] (t:ℂ)) (𝓝 0) := by
        have := (F0.symm.continuous.tendsto p).comp hflim
        rwa [← hF00, F0.symm_apply_apply] at this
      filter_upwards [h1, h3.eventually (ball_mem_nhds 0 hε0)] with w h4 h5
      obtain ⟨q, hq, he⟩ := h4
      rw [← he, F0.symm_apply_apply] at h5
      exact ⟨q, ⟨hq.1, h5⟩, he⟩
    have hS1V : S1 ⊆ V := by
      obtain ⟨w, hw1, hw2⟩ := (hev0.and self_mem_nhdsWithin).exists
      have h1 : f (w + u) ∈ V := hfV _ (hsh u r w hw2)
      have h2 := hS1p.subset_connectedComponentIn hw1 hS1L
      have h3 : V = connectedComponentIn Lᶜ (f (w + u)) := connectedComponentIn_eq h1
      rw [h3]
      exact h2
    have hε' : (ε:ℂ) ≠ 0 := ofReal_ne_zero.2 hε0.ne'
    set F1 : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (ε:ℂ) hε').trans F0 with hF1
    have hF1a : ∀ q, F1 q = F0 ((ε:ℂ) * q) := fun q => rfl
    have hnε : ‖(ε:ℂ)‖ = ε := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
    have hF1sub : F1 '' (IGBlueprint.H ∩ IGBlueprint.D) ⊆ V := by
      rintro _ ⟨q, hq, rfl⟩
      refine hS1V ⟨(ε:ℂ) * q, ⟨?_, ?_⟩, rfl⟩
      · show 0 < ((ε:ℂ) * q).im
        rw [im_ofReal_mul]
        exact mul_pos hε0 hq.1
      · rw [mem_ball_zero_iff, norm_mul, hnε]
        exact mul_lt_of_lt_one_right hε0 (mem_ball_zero_iff.1 hq.2)
    have hS1F1 : S1 ⊆ F1 '' (IGBlueprint.H ∩ IGBlueprint.D) := by
      rintro _ ⟨q, hq, rfl⟩
      refine ⟨(ε:ℂ)⁻¹ * q, ⟨?_, ?_⟩, ?_⟩
      · show 0 < ((ε:ℂ)⁻¹ * q).im
        rw [← ofReal_inv, im_ofReal_mul]
        exact mul_pos (inv_pos.2 hε0) hq.1
      · show (ε:ℂ)⁻¹ * q ∈ ball (0:ℂ) 1
        rw [mem_ball_zero_iff, norm_mul, norm_inv, hnε, inv_mul_lt_iff₀ hε0, mul_one]
        exact mem_ball_zero_iff.1 hq.2
      · rw [hF1a, mul_inv_cancel_left₀ hε']
    have hF1r : F1 '' (Complex.ofReal '' Ioo (-1) 1) ⊆ L := by
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      refine hML i (T i) (htr ⟨((ε * s : ℝ) : ℂ), ⟨ε * s, ?_, rfl⟩, ?_⟩)
      · have h1 : |ε * s| < 1 := by
          rw [abs_mul, abs_of_pos hε0]
          exact (mul_le_of_le_one_left (abs_nonneg _) hε1).trans_lt (abs_lt.2 hs)
        exact abs_lt.1 h1
      · rw [hF1a, ofReal_mul]
    have hF1M : F1 '' (Complex.ofReal '' Ioo (-1) 1) ⊆
        (· + z i) '' insert 0 (η i '' Iic (T i : ℝ)) := by
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      refine htr ⟨((ε * s : ℝ) : ℂ), ⟨ε * s, ?_, rfl⟩, ?_⟩
      · have h1 : |ε * s| < 1 := by
          rw [abs_mul, abs_of_pos hε0]
          exact (mul_le_of_le_one_left (abs_nonneg _) hε1).trans_lt (abs_lt.2 hs)
        exact abs_lt.1 h1
      · rw [hF1a, ofReal_mul]
    -- the extension to the closed half plane near `v`
    set fb : ℂ → ℂ := fun w => if 0 < w.im then f w else fA (gb (w - u)) with hfb
    set R0 : ℝ := r - |t| with hR0d
    have hR0 : 0 < R0 := by rw [hR0d]; linarith
    have hin : ∀ w : ℂ, dist w (v:ℂ) < R0 → ‖w - u‖ < r := by
      intro w hw
      have e : w - (u:ℂ) = (w - (v:ℂ)) + (t:ℂ) := by rw [hv]; push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [Complex.norm_real, Real.norm_eq_abs, ← dist_eq_norm]
      linarith
    have hfbA : EqOn fb (fun w => fA (gb (w - u))) ({w : ℂ | 0 ≤ w.im} ∩ ball (v:ℂ) R0) := by
      intro w hw
      show (if 0 < w.im then f w else fA (gb (w - u))) = fA (gb (w - u))
      split_ifs with h
      · have h1 : w - (u:ℂ) ∈ halfDisk r := by
          refine ⟨?_, mem_ball_zero_iff.2 (hin w (mem_ball.1 hw.2))⟩
          show 0 < (w - (u:ℂ)).im
          simpa using h
        rw [hgbe h1, hfg _ (hrsub h1), sub_add_cancel]
      · rfl
    have hfbc : ContinuousOn fb ({w : ℂ | 0 ≤ w.im} ∩ ball (v:ℂ) R0) := by
      refine ContinuousOn.congr ?_ hfbA
      have h1 : MapsTo (fun w : ℂ => w - u) ({w : ℂ | 0 ≤ w.im} ∩ ball (v:ℂ) R0) (ball 0 r) :=
        fun w hw => mem_ball_zero_iff.2 (hin w (mem_ball.1 hw.2))
      refine hac.comp (hgbd.continuousOn.comp (continuous_id.sub continuous_const).continuousOn h1) ?_
      intro w hw
      show gb (w - u) ∈ closure O
      rcases (show 0 ≤ w.im from hw.1).lt_or_eq with h | h
      · have h2 : w - (u:ℂ) ∈ halfDisk r := by
          refine ⟨?_, h1 hw⟩
          show 0 < (w - (u:ℂ)).im
          simpa using h
        rw [hgbe h2]
        exact subset_closure (hgO (hrsub h2))
      · have h2 : w - (u:ℂ) = ((w.re - u : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
        have h3 : w - (u:ℂ) ∈ ball (0:ℂ) r := h1 hw
        rw [h2, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at h3
        rw [h2]
        exact frontier_subset_closure (hgbf _ h3)
    have hfbe : EqOn fb f U := fun w hw => if_pos hw
    have hF10 : F1 0 = fb v := by
      rw [hF1a, mul_zero, hF00]
      have h1 : ¬ 0 < ((v:ℂ)).im := by simp
      show p = if 0 < ((v:ℂ)).im then f v else fA (gb ((v:ℂ) - u))
      rw [if_neg h1]
      have e : (v:ℂ) - u = t := by rw [hv]; push_cast; ring
      rw [e]
    have hF1ev : ∀ᶠ w in 𝓝[U] (v:ℂ), f w ∈ F1 '' (IGBlueprint.H ∩ IGBlueprint.D) := by
      have h1 : Tendsto (fun w : ℂ => w - u) (𝓝[U] (v:ℂ)) (𝓝 (t:ℂ)) := by
        have e : (t:ℂ) = (v:ℂ) - u := by rw [hv]; push_cast; ring
        rw [e]
        exact ((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun w : ℂ => w - u) (𝓝[U] (v:ℂ)) (𝓝[halfDisk r] (t:ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 ?_
        filter_upwards [self_mem_nhdsWithin, h1.eventually (isOpen_ball.mem_nhds (htb t ht))]
          with w hw hwb
        refine ⟨?_, hwb⟩
        show 0 < (w - (u:ℂ)).im
        simpa using (show 0 < w.im from hw)
      filter_upwards [h2.eventually hev0] with w hw
      rw [sub_add_cancel] at hw
      exact hS1F1 hw
    obtain ⟨r', hr', hbdy, hinj⟩ := access_inj hfd hfi hR0 hfbc hfbe hfim hF10 hF1sub hF1ev
    set R : ℝ := min r' R0 / 2 with hRd
    have hR : 0 < R := half_pos (lt_min hr' hR0)
    have hRr : R < r' := by
      have := min_le_left r' R0
      rw [hRd]; linarith [lt_min hr' hR0]
    have hRR : R < R0 := by
      have := min_le_right r' R0
      rw [hRd]; linarith [lt_min hr' hR0]
    have hcl : ∀ w ∈ closure (halfDisk R), w + (v:ℂ) ∈ {w : ℂ | 0 ≤ w.im} ∩ ball (v:ℂ) R0 ∧
        ‖w‖ ≤ R ∧ 0 ≤ w.im := by
      intro w hw
      have h1 : halfDisk R ⊆ {w : ℂ | 0 ≤ w.im} ∩ closedBall 0 R := fun q hq =>
        ⟨le_of_lt (show 0 < q.im from hq.1), ball_subset_closedBall hq.2⟩
      have h2 := closure_minimal h1
        ((isClosed_le continuous_const continuous_im).inter isClosed_closedBall) hw
      have h3 : ‖w‖ ≤ R := mem_closedBall_zero_iff.1 h2.2
      have h4 : 0 ≤ w.im := h2.1
      refine ⟨⟨?_, ?_⟩, h3, h4⟩
      · show 0 ≤ (w + (v:ℂ)).im
        simpa using h4
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
        exact h3.trans_lt hRR
    have hreal : ∀ w : ℂ, ‖w‖ ≤ R → w.im = 0 →
        w + (v:ℂ) = ((w.re + v : ℝ) : ℂ) ∧ |w.re + v - v| < r' := by
      intro w hw hwi
      refine ⟨Complex.ext (by simp) (by simp [hwi]), ?_⟩
      rw [add_sub_cancel_right]
      exact ((abs_re_le_norm w).trans hw).trans_lt hRr
    refine ⟨i, T i, fun w => fb (w + v), R, hR, ?_, ?_, ?_, ?_, ?_⟩
    · exact hfbc.comp (continuous_id.add continuous_const).continuousOn fun w hw => (hcl w hw).1
    · intro w hw w' hw' h
      change fb (w + v) = fb (w' + v) at h
      obtain ⟨-, hn, hi⟩ := hcl w hw
      obtain ⟨-, hn', hi'⟩ := hcl w' hw'
      have hpos : ∀ q : ℂ, 0 < q.im → 0 < (q + (v:ℂ)).im := fun q hq => by simpa using hq
      have hout : ∀ q : ℂ, ‖q‖ ≤ R → q.im = 0 → fb (q + v) ∈ L := by
        intro q hq hqi
        obtain ⟨e, h1⟩ := hreal q hq hqi
        rw [e]
        exact hF1r (hbdy _ h1)
      have hinV : ∀ q : ℂ, 0 < q.im → fb (q + v) ∈ V := by
        intro q hq
        rw [hfbe (hpos q hq)]
        exact hfV _ (hpos q hq)
      rcases hi.lt_or_eq with h1 | h1 <;> rcases hi'.lt_or_eq with h2 | h2
      · rw [hfbe (hpos w h1), hfbe (hpos w' h2)] at h
        exact add_right_cancel (hfi (hpos w h1) (hpos w' h2) h)
      · exact absurd (h ▸ hout w' hn' h2.symm) (hVL (hinV w h1))
      · exact absurd (h.symm ▸ hout w hn h1.symm) (hVL (hinV w' h2))
      · obtain ⟨e, h3⟩ := hreal w hn h1.symm
        obtain ⟨e', h4⟩ := hreal w' hn' h2.symm
        rw [e, e'] at h
        have h5 := hinj _ _ h3 h4 h
        refine Complex.ext (by linarith) (by rw [← h1, ← h2])
    · have h1 : EqOn (fun w => fb (w + v)) (fun w => f (w + v)) (halfDisk R) := fun w hw =>
        hfbe (hsh v R w hw)
      refine DifferentiableOn.congr (fun w hw => ?_) h1
      exact ((hfd.differentiableAt (hUo.mem_nhds (hsh v R w hw))).comp w
        (differentiableAt_id.add_const _)).differentiableWithinAt
    · exact fun w hw => hfbe (hsh v R w hw)
    · intro y hy
      have h1 : ‖(y:ℂ)‖ ≤ R := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_lt.2 hy).le
      obtain ⟨e, h2⟩ := hreal (y:ℂ) h1 (ofReal_im y)
      obtain ⟨q, hq, he⟩ := hF1M (hbdy _ h2)
      have he' : q + z i = fb ((y:ℂ) + v) := by rw [e]; exact he
      show fb ((y:ℂ) + v) - z i ∈ _
      rw [← he', add_sub_cancel_right]
      exact hq
  -- countably many of these discs suffice
  choose r hr X hXc hP using loc
  obtain ⟨S, hS, hSu⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun u : G => ball (u:ℝ) (r u.1 u.2)) fun _ => isOpen_ball
  refine ⟨E0 ∪ ⋃ u ∈ S, (fun t => (u:ℝ) + t) '' X u.1 u.2,
    hE0.union (hS.biUnion fun u _ => (hXc u.1 u.2).image _), fun v hv => ?_⟩
  have hvG : v ∈ G := by
    by_contra h
    exact hv (Or.inl (hGE h))
  have h1 : v ∈ ⋃ u : G, ball (u:ℝ) (r u.1 u.2) :=
    mem_iUnion.2 ⟨⟨v, hvG⟩, mem_ball_self (hr v hvG)⟩
  rw [← hSu] at h1
  obtain ⟨u, huS, hu⟩ := mem_iUnion₂.1 h1
  have h2 : |v - u.1| < r u.1 u.2 := by rwa [mem_ball, Real.dist_eq] at hu
  have h3 : v - u.1 ∉ X u.1 u.2 := fun h =>
    hv (Or.inr (mem_iUnion₂.2 ⟨u, huS, v - u.1, h, by ring⟩))
  have h4 := hP u.1 u.2 (v - u.1) h2 h3
  rwa [add_sub_cancel] at h4

end IGBlueprint.Lib.G19
