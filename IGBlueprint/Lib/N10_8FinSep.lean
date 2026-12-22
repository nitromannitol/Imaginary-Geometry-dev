import IGBlueprint.Lib.N10_7FinLow
import IGBlueprint.Lib.ChordLaunchSeparation
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N10_3FinRet

/-!
# Node 10.8: planar separation

`cross_far`, `Wc.meets`: a connected set of the closed half-plane that contains `0` and a point beyond a
crosscut meets the crosscut. `leave`: a path from `0` to the pole has an initial part in the plane that goes
far. `regs_of_path`: a path from `0` to the pole along which a chart is high splits the low set of the chart
into a part off the left ray and a part off the right ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N10_8Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N9_3Fin (im_nonneg_of_mem)

theorem pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

theorem mem_closed {z : ℂ} : pt z ∈ closure half ↔ 0 ≤ z.im := by
  refine ⟨im_nonneg_of_mem, fun h => ?_⟩
  rcases h.lt_or_eq with h1 | h1
  · exact subset_closure ⟨z, h1, rfl⟩
  · have : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h1])
    rw [this]; exact realPt_mem _

/-- **A connected set from `0` to a far point meets a connected set between the two rays.** -/
theorem cross_far {J K : Set ℂ} (hJ : IsCompact J) (hJc : IsPreconnected J) (hJi : ∀ z ∈ J, 0 ≤ z.im)
    {xL xR : ℝ} (hL0 : xL < 0) (hR0 : 0 < xR) (hL : (xL : ℂ) ∈ J) (hR : (xR : ℂ) ∈ J)
    (hK : IsPreconnected K) (hKi : ∀ z ∈ K, 0 ≤ z.im) (h0 : (0 : ℂ) ∈ K) {b : ℂ} (hb : b ∈ K)
    (hbJ : ∀ z ∈ J, ‖z‖ < ‖b‖) : (K ∩ J).Nonempty := by
  by_contra hn
  have h1 : ∀ z ∈ K, z ∉ J := fun z hz hz' => hn ⟨z, hz, hz'⟩
  refine N15_1.separates hJ hJc hJi (h1 0 h0) hL0 hR0 hL hR hbJ
    (hK.subset_connectedComponentIn h0 (fun z hz => ?_) hb)
  rintro (h | ⟨w, hw, rfl⟩)
  · exact h1 z hz h
  · have h2 := hKi _ hz
    have h3 := hJi _ hw
    rw [Complex.conj_im] at h2
    have h4 : w.im = 0 := by linarith
    exact h1 _ hz (by rwa [Complex.conj_eq_iff_im.2 h4])

/-- A crosscut of the half-plane from the left ray to the right ray, as a path. -/
structure Wc (γ : ℝ → Sph) (a : Side → ℝ) : Prop where
  cont : ContinuousOn γ (Icc 0 1)
  inj : InjOn γ (Icc 0 1)
  pos : ∀ s, 0 < a s
  zero : γ 0 = realPt (-a .left)
  one : γ 1 = realPt (a .right)
  up : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ half

/-- The trace of a crosscut. -/
def tr (γ : ℝ → Sph) : Set Sph := γ '' Icc 0 1

namespace Wc

variable {γ : ℝ → Sph} {a : Side → ℝ}

theorem compact (h : Wc γ a) : IsCompact (tr γ) := isCompact_Icc.image_of_continuousOn h.cont

theorem closed (h : Wc γ a) : IsClosed (tr γ) := h.compact.isClosed

theorem cases (h : Wc γ a) {p : Sph} (hp : p ∈ tr γ) : p ∈ half ∨ ∃ s : Side, p = realPt (s.sign * a s) := by
  obtain ⟨t, ht, rfl⟩ := hp
  rcases ht.1.eq_or_lt with rfl | h1
  · exact Or.inr ⟨.left, by rw [h.zero]; simp [Side.sign]⟩
  rcases ht.2.eq_or_lt with rfl | h2
  · exact Or.inr ⟨.right, by rw [h.one]; simp [Side.sign]⟩
  · exact Or.inl (h.up t ⟨h1, h2⟩)

theorem end_mem (h : Wc γ a) (s : Side) : realPt (s.sign * a s) ∈ tr γ := by
  cases s
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [h.zero]; simp [Side.sign]⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [h.one]; simp [Side.sign]⟩

theorem sub (h : Wc γ a) : tr γ ⊆ closure half := fun p hp => by
  rcases h.cases hp with h1 | ⟨s, rfl⟩
  · exact subset_closure h1
  · exact realPt_mem _

theorem ne_pole (h : Wc γ a) {p : Sph} (hp : p ∈ tr γ) : p ≠ pole := by
  rcases h.cases hp with ⟨z, -, rfl⟩ | ⟨s, rfl⟩ <;> exact OnePoint.coe_ne_infty _

theorem ne_zero (h : Wc γ a) : pt 0 ∉ tr γ := fun hp => by
  rcases h.cases hp with ⟨z, hz, e⟩ | ⟨s, e⟩
  · have hz' : 0 < z.im := hz
    rw [pt_inj e] at hz'; exact lt_irrefl _ hz'
  · rw [← realPt_zero] at e
    have h1 := realPt_inj e
    have h2 : s.sign * (s.sign * a s) = a s := by rw [← mul_assoc, sign_sq, one_mul]
    rw [← h1, mul_zero] at h2
    exact (h.pos s).ne h2

/-- The trace in the plane. -/
def pl (γ : ℝ → Sph) : Set ℂ := {z | pt z ∈ tr γ}

theorem pl_eq (h : Wc γ a) : pl γ = value '' tr γ := by
  ext z
  constructor
  · intro hz; exact ⟨pt z, hz, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    show pt (value p) ∈ tr γ
    rwa [N17_2Chart.pt_value (h.ne_pole hp)]

theorem value_cont {K : Set Sph} (hK : pole ∉ K) : ContinuousOn value K := by
  intro p hp
  have hp' : p ≠ pole := fun e => hK (e ▸ hp)
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp'
  | coe z =>
    refine ContinuousAt.continuousWithinAt ?_
    exact OnePoint.continuousAt_coe.2 (show ContinuousAt (fun w : ℂ => w) z from continuousAt_id)

theorem pl_compact (h : Wc γ a) : IsCompact (pl γ) := by
  rw [h.pl_eq]
  exact h.compact.image_of_continuousOn (value_cont fun hp => h.ne_pole hp rfl)

theorem pl_conn (h : Wc γ a) : IsPreconnected (pl γ) := by
  rw [h.pl_eq]
  exact (isPreconnected_Icc.image _ h.cont).image _ (value_cont fun hp => h.ne_pole hp rfl)

theorem pl_im (h : Wc γ a) : ∀ z ∈ pl γ, 0 ≤ z.im := fun _ hz => mem_closed.1 (h.sub hz)

/-- A connected set that contains `0` and a far point meets the crosscut. -/
theorem meets_far (h : Wc γ a) {K : Set ℂ} (hK : IsPreconnected K) (hKi : ∀ z ∈ K, 0 ≤ z.im)
    (h0 : (0 : ℂ) ∈ K) {b : ℂ} (hb : b ∈ K) (hbJ : ∀ z ∈ pl γ, ‖z‖ < ‖b‖) : (K ∩ pl γ).Nonempty := by
  have h1 := h.end_mem .left
  have h2 := h.end_mem .right
  refine cross_far h.pl_compact h.pl_conn h.pl_im (xL := Side.left.sign * a .left)
    (xR := Side.right.sign * a .right) ?_ ?_ h1 h2 hK hKi h0 hb hbJ
  · have := h.pos .left; simp only [Side.sign]; linarith
  · have := h.pos .right; simp only [Side.sign]; linarith

/-- **A connected set that contains `0` and a point of a ray beyond the crosscut meets it.** -/
theorem meets (h : Wc γ a) {K : Set ℂ} (hK : IsPreconnected K) (hKi : ∀ z ∈ K, 0 ≤ z.im)
    (h0 : (0 : ℂ) ∈ K) {s : Side} {x : ℝ} (hx : a s ≤ x) (hb : ((s.sign * x : ℝ) : ℂ) ∈ K) :
    (K ∩ pl γ).Nonempty := by
  obtain ⟨M, hM⟩ := h.pl_compact.isBounded.exists_norm_le
  set X := max x (M + 1) with hX
  have hX0 : 0 < X := (h.pos s).trans_le (hx.trans (le_max_left _ _))
  set I : Set ℂ := (fun y : ℝ => ((s.sign * y : ℝ) : ℂ)) '' Icc x X with hI
  have hIc : IsPreconnected I := isPreconnected_Icc.image _ (by fun_prop)
  have hxI : ((s.sign * x : ℝ) : ℂ) ∈ I := ⟨x, ⟨le_rfl, le_max_left _ _⟩, rfl⟩
  have hKI : IsPreconnected (K ∪ I) := hK.union _ hb hxI hIc
  have habs : |s.sign| = 1 := by cases s <;> simp [Side.sign]
  obtain ⟨z, hz, hzJ⟩ := h.meets_far hKI (by
    rintro z (hz | ⟨y, -, rfl⟩)
    · exact hKi z hz
    · simp) (Or.inl h0) (b := ((s.sign * X : ℝ) : ℂ))
    (Or.inr ⟨X, ⟨le_max_left _ _, le_rfl⟩, rfl⟩) (fun z hz => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, habs, one_mul, abs_of_pos hX0]
      have := hM z hz
      have := le_max_right x (M + 1)
      linarith)
  rcases hz with hz | ⟨y, hy, rfl⟩
  · exact ⟨z, hz, hzJ⟩
  · -- the only point of the segment on the crosscut is its first point
    have hyx : y = x := by
      rcases h.cases hzJ with h1 | ⟨σ, h1⟩
      · exact absurd h1 (realPt_not_half _)
      · have h2 : s.sign * y = σ.sign * a σ := realPt_inj h1
        have hy0 : 0 < y := (h.pos s).trans_le (hx.trans hy.1)
        have h3 := h.pos σ
        have h4 : y = a s := by
          cases s <;> cases σ <;> simp only [Side.sign, one_mul, neg_mul, neg_inj] at h2 <;>
            first | exact h2 | (exfalso; linarith)
        exact le_antisymm (h4.le.trans hx) hy.1
    subst hyx
    exact ⟨_, hb, hzJ⟩

end Wc

/-- **A path from `0` to the pole goes far before it reaches the pole.** -/
theorem leave {d : ℝ → Sph} (hd : ContinuousOn d (Icc 0 1)) (h0 : d 0 = pt 0) (h1 : d 1 = pole)
    {R : ℝ} (hR : 0 < R) :
    ∃ t ∈ Icc (0 : ℝ) 1, (∀ u ∈ Icc 0 t, d u ≠ pole) ∧ R ≤ ‖value (d t)‖ := by
  set S : Set ℝ := Icc 0 1 ∩ d ⁻¹' (N8_2Fin.outB R) with hS
  have hSc : IsClosed S := hd.preimage_isClosed_of_isClosed isClosed_Icc (N8_2Fin.isClosed_outB R)
  have hS1 : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by
    show d 1 ∈ N8_2Fin.outB R; rw [h1]; exact Or.inl rfl⟩
  have hSb : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set t := sInf S with ht
  have htS : t ∈ S := hSc.csInf_mem ⟨1, hS1⟩ hSb
  have hin : ∀ u ∈ Ico 0 t, d u ∈ lowC R := fun u hu => by
    have h2 : d u ∉ N8_2Fin.outB R := fun h =>
      absurd (csInf_le hSb (show u ∈ S from ⟨⟨hu.1, hu.2.le.trans htS.1.2⟩, h⟩)) (not_le.2 hu.2)
    have h3 : d u ≠ pole := fun e => h2 (by rw [e]; exact Or.inl rfl)
    rw [N8_2Fin.outB_eq, ← N17_2Chart.pt_value h3, N8_3Fin.pt_mem_farSet, not_le] at h2
    rw [← N17_2Chart.pt_value h3]
    exact mem_lowC.2 h2.le
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne htS.1.1 fun e => ?_
    have h2 := htS.2
    rw [mem_preimage, ← e, h0, N8_2Fin.outB_eq, N8_3Fin.pt_mem_farSet, norm_zero] at h2
    linarith
  have htl : d t ∈ lowC R := by
    have h2 : t ∈ closure (Ico 0 t) := by rw [closure_Ico ht0.ne]; exact ⟨ht0.le, le_rfl⟩
    have h3 : ContinuousWithinAt d (Ico 0 t) t :=
      (hd t htS.1).mono fun u hu => ⟨hu.1, hu.2.le.trans htS.1.2⟩
    have h4 := h3.mem_closure_image h2
    exact closure_minimal (by rintro _ ⟨u, hu, rfl⟩; exact hin u hu) (isClosed_lowC R) h4
  have hne : ∀ u ∈ Icc 0 t, d u ≠ pole := fun u hu e => by
    rcases hu.2.lt_or_eq with h2 | h2
    · exact pole_lowC R (e ▸ hin u ⟨hu.1, h2⟩)
    · exact pole_lowC R (e ▸ h2 ▸ htl)
  refine ⟨t, htS.1, hne, ?_⟩
  have h2 := htS.2
  rw [mem_preimage, ← N17_2Chart.pt_value (hne t ⟨ht0.le, le_rfl⟩), N8_2Fin.outB_eq,
    N8_3Fin.pt_mem_farSet] at h2
  exact h2

/-- The fold of the plane onto the closed upper half-plane. -/
def fold (z : ℂ) : ℂ := ⟨z.re, |z.im|⟩

theorem continuous_fold : Continuous fold := by
  have e : fold = fun z : ℂ => (z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * Complex.I := by
    funext z; exact Complex.ext (by simp [fold]) (by simp [fold])
  rw [e]
  fun_prop

theorem fold_im (z : ℂ) : 0 ≤ (fold z).im := abs_nonneg _

theorem fold_of {z : ℂ} (hz : 0 ≤ z.im) : fold z = z := Complex.ext rfl (abs_of_nonneg hz)

/-- **The two sides of a high path.** -/
theorem regs_of_path {Ψ : SphereMap} (hΨ : ContinuousOn Ψ (closure half)) {d : ℝ → Sph}
    (hd : ContinuousOn d (Icc 0 1)) (h0 : d 0 = pt 0) (h1 : d 1 = pole)
    (hdc : ∀ t ∈ Icc (0 : ℝ) 1, d t ∈ closure half) {R : ℝ}
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, Ψ (d t) ∉ lowC R) {r : ℝ} (hr : r < R) :
    ∃ V : Side → Set Sph, (∀ s, Reg Ψ s (V s) r) ∧
      ∀ p ∈ closure half, Ψ p ∈ lowC r → p ∈ V .left ∨ p ∈ V .right := by
  set O : Set ℂ := {z | Ψ (pt (fold z)) ∈ pt '' ball (0 : ℂ) R} with hO
  have hOo : IsOpen O := by
    have h2 : Continuous fun z => Ψ (pt (fold z)) :=
      hΨ.comp_continuous (OnePoint.continuous_coe.comp continuous_fold) fun z => mem_closed.2 (fold_im z)
    exact (OnePoint.isOpenMap_coe _ isOpen_ball).preimage h2
  have hlow : ∀ {p : Sph}, p ∈ pt '' ball (0 : ℂ) R → p ∈ lowC R := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_lowC.2 (mem_ball_zero_iff.1 hz).le
  have hlow' : ∀ {p : Sph}, p ∈ lowC r → p ∈ pt '' ball (0 : ℂ) R := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt hr), rfl⟩
  have h00 : Ψ (pt 0) ∉ lowC R := h0 ▸ hh 0 ⟨le_rfl, zero_le_one⟩
  have h11 : Ψ pole ∉ lowC R := h1 ▸ hh 1 ⟨zero_le_one, le_rfl⟩
  have hOm : ∀ {z : ℂ}, 0 ≤ z.im → Ψ (pt z) ∈ lowC r → z ∈ O := fun {z} hz h => by
    show Ψ (pt (fold z)) ∈ pt '' ball (0 : ℂ) R
    rw [fold_of hz]; exact hlow' h
  set U : Side → Set ℂ := fun s => {z | z ∈ O ∧ ∀ x : ℝ, 0 < s.sign * x → (x : ℂ) ∉ connectedComponentIn O z}
    with hU
  have hUs : ∀ (s : Side) (z : ℂ), z ∈ U s → connectedComponentIn O z ⊆ U s := fun s z hz w hw =>
    ⟨connectedComponentIn_subset O z hw, by rw [← connectedComponentIn_eq hw]; exact hz.2⟩
  have hUo : ∀ s, IsOpen (U s) := fun s => isOpen_iff_mem_nhds.2 fun z hz =>
    mem_of_superset (hOo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hz.1)) (hUs s z hz)
  refine ⟨fun s => pt '' U s ∩ closure half, fun s => ⟨⟨_, OnePoint.isOpenMap_coe _ (hUo s), rfl⟩, ?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨⟨z, hz, e⟩, -⟩
    have h2 : Ψ (pt (fold z)) ∈ pt '' ball (0 : ℂ) R := hz.1
    rw [pt_inj e, fold_of (by simp)] at h2
    exact h00 (hlow h2)
  · rintro ⟨⟨z, -, e⟩, -⟩
    exact OnePoint.coe_ne_infty z e
  · intro p hp hpc hor hpl
    have hpp : p ≠ pole := fun e => h11 (by rw [← e]; exact lowC_mono hr.le hpl)
    obtain ⟨z, rfl⟩ : ∃ z, pt z = p := ⟨_, N17_2Chart.pt_value hpp⟩
    have hz := mem_closed.1 hp
    have hzO := hOm hz hpl
    have hzV : z ∈ U s := by
      obtain ⟨q, hq, ⟨w, hw, hwq⟩, -⟩ := mem_closure_iff_nhds.1 hpc _
        ((OnePoint.isOpenMap_coe _ hOo.connectedComponentIn).mem_nhds ⟨z, mem_connectedComponentIn hzO, rfl⟩)
      obtain ⟨w', hw', e⟩ := hq
      have : w = w' := pt_inj (hwq.trans e.symm)
      subst this
      have h2 := connectedComponentIn_eq hw'
      exact hUs s w hw (by rw [← h2]; exact mem_connectedComponentIn hzO)
    rcases hor with h2 | ⟨x, hx, e⟩
    · exact h2 ⟨⟨z, hzV, rfl⟩, hp⟩
    · have : (x : ℂ) = z := pt_inj e
      exact hzV.2 x hx (by rw [this]; exact mem_connectedComponentIn hzO)
  · intro p hp hpl
    have hpp : p ≠ pole := fun e => h11 (by rw [← e]; exact lowC_mono hr.le hpl)
    obtain ⟨z, rfl⟩ : ∃ z, pt z = p := ⟨_, N17_2Chart.pt_value hpp⟩
    have hz := mem_closed.1 hp
    have hzO := hOm hz hpl
    by_contra hn
    have key : ∀ s : Side, z ∉ U s → ∃ x : ℝ, 0 < s.sign * x ∧ (x : ℂ) ∈ connectedComponentIn O z := by
      intro s hs
      by_contra hc
      push Not at hc
      exact hs ⟨hzO, hc⟩
    obtain ⟨x₁, hx₁, hm₁⟩ := key .left fun h => hn (Or.inl ⟨⟨z, h, rfl⟩, hp⟩)
    obtain ⟨x₂, hx₂, hm₂⟩ := key .right fun h => hn (Or.inr ⟨⟨z, h, rfl⟩, hp⟩)
    have hx₁' : x₁ < 0 := by simp only [Side.sign] at hx₁; linarith
    have hx₂' : 0 < x₂ := by simp only [Side.sign] at hx₂; linarith
    have hcn : IsConnected (connectedComponentIn O z) :=
      ⟨⟨z, mem_connectedComponentIn hzO⟩, isPreconnected_connectedComponentIn⟩
    obtain ⟨p, hpO⟩ := (hOo.connectedComponentIn.isConnected_iff_isPathConnected.1 hcn).joinedIn _ hm₁ _ hm₂
    set J : Set ℂ := range fun t => fold (p t) with hJ
    have hJk : IsCompact J := isCompact_range (continuous_fold.comp p.continuous)
    have hJcn : IsPreconnected J := isPreconnected_range (continuous_fold.comp p.continuous)
    have hreal : ∀ x : ℝ, fold (x : ℂ) = x := fun x => fold_of (by simp)
    obtain ⟨M, hM⟩ := hJk.isBounded.exists_norm_le
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ ⟨0, rfl⟩)
    obtain ⟨t, ht, htp, htM⟩ := leave hd h0 h1 (R := M + 1) (by linarith)
    have hsub : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
    set K : Set ℂ := (fun u => value (d u)) '' Icc 0 t with hK
    have hKc : IsPreconnected K := isPreconnected_Icc.image _
      ((Wc.value_cont (K := d '' Icc 0 t) (by rintro ⟨u, hu, e⟩; exact htp u hu e)).comp
        (hd.mono hsub) fun u hu => ⟨u, hu, rfl⟩)
    have h0K : (0 : ℂ) ∈ K := ⟨0, ⟨le_rfl, ht.1⟩, by show value (d 0) = 0; rw [h0]; rfl⟩
    have hKi : ∀ w ∈ K, 0 ≤ w.im := by
      rintro _ ⟨u, hu, rfl⟩
      exact mem_closed.1 (by rw [N17_2Chart.pt_value (htp u hu)]; exact hdc u (hsub hu))
    obtain ⟨w, ⟨u, hu, e⟩, v, rfl⟩ := cross_far hJk hJcn (by rintro _ ⟨v, rfl⟩; exact fold_im _) hx₁' hx₂'
      ⟨0, by show fold (p 0) = _; rw [p.source, hreal]⟩ ⟨1, by show fold (p 1) = _; rw [p.target, hreal]⟩
      hKc hKi h0K (b := value (d t)) ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩
      (fun w hw => (hM w hw).trans_lt (by linarith))
    have h2 : Ψ (pt (fold (p v))) ∈ pt '' ball (0 : ℂ) R := connectedComponentIn_subset O z (hpO v)
    have h3 : pt (fold (p v)) = d u := by
      rw [← N17_2Chart.pt_value (htp u hu)]; exact congrArg pt e.symm
    rw [h3] at h2
    exact hh u (hsub hu) (hlow h2)

end IGBlueprint.Lib.N10_8Fin
