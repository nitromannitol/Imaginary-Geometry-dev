import IGBlueprint.Lib.N30_1FinKoebeDefs
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import QuantumZipper.Proofs.Complex.TopoSep

/-!
# Univalent maps between the outsides of two compact sets (for `GoalSetup`)

`Iso K L f g`: `f : Kᶜ → Lᶜ` and `g : Lᶜ → Kᶜ` are inverse to each other, holomorphic, and equal to
`z + o(1)` at infinity. A normalized conformal bijection has such an inverse (`exists_iso`). If `S`
contains `K` and is open (compact), so is `L ∪ f '' (S \ K)` (`Iso.fill_open`, `Iso.fill_cpt`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N30_1FinKoebe

/-- A map which is close to the identity far out covers a neighbourhood of infinity. -/
theorem cover_inf {f : ℂ → ℂ} {M D : ℝ} (hc : ContinuousOn f {z | M ≤ ‖z‖})
    (ho : IsOpen (f '' {z | M < ‖z‖})) (hb : ∀ z, M ≤ ‖z‖ → ‖f z - z‖ ≤ D) :
    {w : ℂ | M + D < ‖w‖} ⊆ f '' {z | M < ‖z‖} := by
  have low : ∀ z, M ≤ ‖z‖ → ‖z‖ ≤ ‖f z‖ + D := fun z hz => by
    have := norm_sub_norm_le z (f z)
    rw [norm_sub_rev] at this
    linarith [hb z hz]
  have up : ∀ z, M ≤ ‖z‖ → ‖f z‖ ≤ ‖z‖ + D := fun z hz => by
    linarith [norm_sub_norm_le (f z) z, hb z hz]
  refine (QuantumZipper.CA.Topo.isPreconnected_setOf_lt_norm (M + D)).subset_of_closure_inter_subset
    ho ?_ ?_
  · set t : ℝ := |M| + 2 * |D| + 1 with ht
    have ht0 : 0 ≤ t := by positivity
    have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0]
    have hM : M < ‖(t : ℂ)‖ := by rw [hn]; linarith [le_abs_self M, abs_nonneg D]
    refine ⟨f t, ?_, mem_image_of_mem f hM⟩
    have := low t hM.le
    rw [hn] at this
    change M + D < ‖f t‖
    linarith [le_abs_self M, le_abs_self D]
  · rintro w ⟨hw, hwn⟩
    set T : Set ℂ := {z | M ≤ ‖z‖} ∩ closedBall 0 (‖w‖ + 1 + D) with hT
    have hTc : IsCompact T :=
      (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
    have hfT : IsClosed (f '' T) := (hTc.image_of_continuousOn (hc.mono inter_subset_left)).isClosed
    have h1 : w ∈ closure (ball w 1 ∩ f '' {z | M < ‖z‖}) :=
      isOpen_ball.inter_closure ⟨mem_ball_self one_pos, hw⟩
    have h2 : ball w 1 ∩ f '' {z | M < ‖z‖} ⊆ f '' T := by
      rintro _ ⟨hv, z, hz, rfl⟩
      have hz' : M < ‖z‖ := hz
      refine mem_image_of_mem f ⟨mem_ofPred.2 hz'.le, ?_⟩
      rw [mem_closedBall_zero_iff]
      rw [mem_ball_iff_norm] at hv
      linarith [low z hz'.le, norm_sub_norm_le (f z) w]
    obtain ⟨z, hz, rfl⟩ := closure_minimal h2 hfT h1
    have hz1 : M ≤ ‖z‖ := hz.1
    refine mem_image_of_mem f (mem_ofPred.2 (lt_of_le_of_ne hz1 fun h => ?_))
    have : M + D < ‖f z‖ := hwn
    linarith [up z hz1]

/-- Inverse univalent maps between the outsides of two compact sets, normalized at infinity. -/
structure Iso (K L : Set ℂ) (f g : ℂ → ℂ) : Prop where
  cK : IsCompact K
  cL : IsCompact L
  df : DifferentiableOn ℂ f Kᶜ
  dg : DifferentiableOn ℂ g Lᶜ
  mf : MapsTo f Kᶜ Lᶜ
  mg : MapsTo g Lᶜ Kᶜ
  gf : ∀ z ∈ Kᶜ, g (f z) = z
  fg : ∀ w ∈ Lᶜ, f (g w) = w
  nf : Tendsto (fun z => f z - z) (Bornology.cobounded ℂ) (𝓝 0)
  ng : Tendsto (fun z => g z - z) (Bornology.cobounded ℂ) (𝓝 0)

/-- `f z - z → 0` in terms of `ε`. -/
theorem near_inf {f : ℂ → ℂ} (h : Tendsto (fun z => f z - z) (Bornology.cobounded ℂ) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, ∀ z, M ≤ ‖z‖ → ‖f z - z‖ < ε := by
  have h1 := h.eventually (ball_mem_nhds 0 hε)
  rw [← comap_norm_atTop, eventually_comap] at h1
  obtain ⟨M, hM⟩ := eventually_atTop.1 h1
  exact ⟨M, fun z hz => mem_ball_zero_iff.1 (hM _ hz z rfl)⟩

theorem inf_of_near {f : ℂ → ℂ} (h : ∀ ε > 0, ∃ M : ℝ, ∀ z, M ≤ ‖z‖ → ‖f z - z‖ < ε) :
    Tendsto (fun z => f z - z) (Bornology.cobounded ℂ) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨M, hM⟩ := h ε hε
  rw [← comap_norm_atTop, eventually_comap]
  filter_upwards [eventually_ge_atTop M] with a ha z hz
  rw [dist_zero_right]
  exact hM z (hz.symm ▸ ha)

/-- A normalized map tends to infinity at infinity. -/
theorem tendsto_cobounded {f : ℂ → ℂ}
    (h : Tendsto (fun z => f z - z) (Bornology.cobounded ℂ) (𝓝 0)) :
    Tendsto f (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono' _ ?_
    (tendsto_atTop_add_const_right _ (-1 : ℝ) (tendsto_norm_cobounded_atTop (E := ℂ)))
  filter_upwards [h.eventually (ball_mem_nhds 0 one_pos)] with z hz
  have h1 := mem_ball_zero_iff.1 hz
  have := norm_sub_norm_le z (f z)
  rw [norm_sub_rev] at this
  linarith

/-- **The inverse of a normalized conformal bijection.** -/
theorem exists_iso {K L : Set ℂ} {f : ℂ → ℂ} (hK : IsCompact K) (hL : IsCompact L)
    (hf : Uni K f) (hb : BijOn f Kᶜ Lᶜ) : ∃ g, Iso K L f g := by
  have hU : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  set g := (QuantumZipper.CA.univalentOPH hU hf.diff hf.inj).symm with hg
  have hi : f '' Kᶜ = Lᶜ := hb.image_eq
  have gf : ∀ z ∈ Kᶜ, g (f z) = z := fun z hz =>
    QuantumZipper.CA.univalentOPH_symm_apply_apply hU hf.diff hf.inj hz
  have mg : MapsTo g Lᶜ Kᶜ := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hi ▸ hw
    rwa [gf z hz]
  have fg : ∀ w ∈ Lᶜ, f (g w) = w := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hi ▸ hw
    rw [gf z hz]
  refine ⟨g, hK, hL, hf.diff, hi ▸ QuantumZipper.CA.differentiableOn_univalentOPH_symm hU hf.diff
    hf.inj, hb.mapsTo, mg, gf, fg, hf.inf, inf_of_near fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := near_inf hf.inf hε
  obtain ⟨T, hT⟩ := hK.isBounded.subset_ball 0
  set N := max M T with hN
  have hs : {z : ℂ | N ≤ ‖z‖} ⊆ Kᶜ := fun z hz hzK => by
    have h1 := mem_ball_zero_iff.1 (hT hzK)
    exact absurd (le_trans (le_max_right M T) hz) (not_le.2 h1)
  have hs' : {z : ℂ | N < ‖z‖} ⊆ {z : ℂ | N ≤ ‖z‖} := fun z hz =>
    mem_ofPred.2 (le_of_lt (mem_ofPred.1 hz))
  have hc := cover_inf (f := f) (M := N) (D := ε) (hf.diff.continuousOn.mono hs)
    (QuantumZipper.CA.isOpen_image_of_injOn hU hf.diff hf.inj
      (isOpen_lt continuous_const continuous_norm) (hs'.trans hs))
    fun z hz => (hM z (le_trans (le_max_left M T) hz)).le
  refine ⟨N + ε + 1, fun w hw => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hc (show N + ε < ‖w‖ by linarith)
  rw [gf z (hs (hs' hz)), norm_sub_rev]
  exact hM z (le_trans (le_max_left M T) (le_of_lt hz))

namespace Iso

variable {K L : Set ℂ} {f g : ℂ → ℂ}

theorem symm (h : Iso K L f g) : Iso L K g f :=
  ⟨h.cL, h.cK, h.dg, h.df, h.mg, h.mf, h.fg, h.gf, h.ng, h.nf⟩

theorem injOn (h : Iso K L f g) : InjOn f Kᶜ := fun x hx y hy e => by
  rw [← h.gf x hx, ← h.gf y hy, e]

theorem uni (h : Iso K L f g) : Uni K f := ⟨h.df, h.injOn, h.nf⟩

theorem bijOn (h : Iso K L f g) : BijOn f Kᶜ Lᶜ :=
  ⟨h.mf, h.injOn, fun w hw => ⟨g w, h.mg hw, h.fg w hw⟩⟩

theorem opn (h : Iso K L f g) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ Kᶜ) : IsOpen (f '' U) :=
  QuantumZipper.CA.isOpen_image_of_injOn h.cK.isClosed.isOpen_compl h.df h.injOn hU hs

theorem cpt (h : Iso K L f g) {S : Set ℂ} (hS : IsCompact S) (hs : S ⊆ Kᶜ) : IsCompact (f '' S) :=
  hS.image_of_continuousOn (h.df.continuousOn.mono hs)

/-- Images of bounded sets are bounded. -/
theorem norm_le (h : Iso K L f g) : ∃ M : ℝ, ∀ z ∈ Kᶜ, ‖f z‖ ≤ max M (‖z‖ + 1) := by
  obtain ⟨M, hM⟩ := near_inf h.ng one_pos
  refine ⟨M, fun z hz => ?_⟩
  rcases le_total ‖f z‖ M with h1 | h1
  · exact h1.trans (le_max_left _ _)
  · have h2 := hM _ h1
    rw [h.gf z hz, norm_sub_rev] at h2
    exact le_trans (by linarith [norm_sub_norm_le (f z) z]) (le_max_right _ _)

theorem closed (h : Iso K L f g) {F : Set ℂ} (hF : IsClosed F) (hs : F ⊆ Kᶜ) :
    IsClosed (f '' F) := by
  obtain ⟨M, hM⟩ := h.symm.norm_le
  refine isClosed_of_closure_subset fun w hw => ?_
  set T : Set ℂ := F ∩ closedBall 0 (max M (‖w‖ + 2)) with hT
  have hTc : IsCompact T := (isCompact_closedBall _ _).inter_left hF
  have hfT : IsClosed (f '' T) := (h.cpt hTc (inter_subset_left.trans hs)).isClosed
  have h1 : w ∈ closure (ball w 1 ∩ f '' F) :=
    isOpen_ball.inter_closure ⟨mem_ball_self one_pos, hw⟩
  have h2 : ball w 1 ∩ f '' F ⊆ f '' T := by
    rintro _ ⟨hv, z, hz, rfl⟩
    refine mem_image_of_mem f ⟨hz, ?_⟩
    rw [mem_closedBall_zero_iff]
    rw [mem_ball_iff_norm] at hv
    have h3 := hM (f z) (h.mf (hs hz))
    rw [h.gf z (hs hz)] at h3
    exact h3.trans (max_le_max le_rfl (by linarith [norm_sub_norm_le (f z) w]))
  exact image_mono inter_subset_left (closure_minimal h2 hfT h1)

theorem fill_compl (h : Iso K L f g) {S : Set ℂ} (hS : K ⊆ S) :
    (L ∪ f '' (S \ K))ᶜ = f '' Sᶜ := by
  ext w
  constructor
  · intro hw
    have hL : w ∈ Lᶜ := fun h1 => hw (Or.inl h1)
    refine ⟨g w, fun h1 => hw (Or.inr ⟨g w, ⟨h1, h.mg hL⟩, h.fg w hL⟩), h.fg w hL⟩
  · rintro ⟨z, hz, rfl⟩ (h1 | ⟨y, hy, e⟩)
    · exact h.mf (fun h2 => hz (hS h2)) h1
    · have := h.injOn hy.2 (fun h2 => hz (hS h2)) e
      exact hz (this ▸ hy.1)

/-- Filling the hole of the image of an open neighbourhood gives an open set. -/
theorem fill_open (h : Iso K L f g) {S : Set ℂ} (hS : K ⊆ S) (ho : IsOpen S) :
    IsOpen (L ∪ f '' (S \ K)) := by
  rw [← isClosed_compl_iff, h.fill_compl hS]
  exact h.closed ho.isClosed_compl (compl_subset_compl.2 hS)

/-- Filling the hole of the image of a compact neighbourhood gives a compact set. -/
theorem fill_cpt (h : Iso K L f g) {S : Set ℂ} (hS : K ⊆ S) (hc : IsCompact S) :
    IsCompact (L ∪ f '' (S \ K)) := by
  refine isCompact_of_isClosed_isBounded ?_ (h.cL.isBounded.union ?_)
  · rw [← isOpen_compl_iff, h.fill_compl hS]
    exact h.opn hc.isClosed.isOpen_compl (compl_subset_compl.2 hS)
  · obtain ⟨M, hM⟩ := h.norm_le
    obtain ⟨T, hT⟩ := hc.isBounded.subset_closedBall 0
    refine isBounded_iff_forall_norm_le.2 ⟨max M (T + 1), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hM z hz.2).trans (max_le_max le_rfl
      (by linarith [mem_closedBall_zero_iff.1 (hT hz.1)]))

end Iso

/-- The input `GoalRiemann` with the inverse map. -/
theorem riemann_iso (hG : GoalRiemann) {K : Set ℂ} (h1 : IsCompact K) (h2 : IsConnected K)
    (h3 : K.Nontrivial) (h4 : IsConnected Kᶜ) :
    ∃ (c : ℂ) (r : ℝ) (f g : ℂ → ℂ), 0 < r ∧ Iso K (closedBall c r) f g := by
  obtain ⟨c, r, g, hr, hu, hb⟩ := hG K h1 h2 h3 h4
  obtain ⟨f, hf⟩ := exists_iso (isCompact_closedBall c r) h1 hu hb
  exact ⟨c, r, f, g, hr, hf.symm⟩

end IGBlueprint.Lib.N30_1FinKoebe
