import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N27_1_BothGrounded
import IGBlueprint.Lib.N27_1_TransferBound
import IGBlueprint.Lib.N27_1_TransferFlanks
import IGBlueprint.Lib.N27_1_TransferReceiver
import IGBlueprint.Lib.N27_1_StartLimit
import IGBlueprint.Lib.N27_1_EndLimit
import IGBlueprint.Lib.N27_1_CollarIntervals
import IGBlueprint.Lib.N25_6GroundedRepresentative
import IGBlueprint.Lib.N27_1RefTail
import IGBlueprint.Lib.N30_2AroundBase
import IGBlueprint.Lib.N27_1Data
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N25_6

variable {i : ℕ} {s : ℚ} {k d y : ℝ} {e : Side} {r : Rec}
    {f : ℂ → ℂ} {a m : ℂ → ℝ} {I : Set ℝ} {obs : Window}

/-- IG 27.1 piece 3.01: the representative keeps the phase bound and the wall collars. -/
theorem intervalData (hk : flowing k) (hr : ReadyAt i s k e r y f a)
    {M : Fld WallU} (hv : Greenian (cutResidual WallU r))
    (he : points (cutResidual WallU r) = points WallU \ r.2.trace r.1)
    (hg : r.2.grounded (Seed.flow k 0 0) (fun _ => e.sign * lam k) r.1 M)
    (hm : Harmonic (points (cutResidual WallU r)) m)
    (hp : Represents M (points (cutResidual WallU r)) m) :
    (∃ C : ℝ, ∀ᶠ z in 𝓝[IGBlueprint.H] (0 : ℂ), |m (f z) - chi k * a z| ≤ C) ∧
    ∃ I : Set ℝ, IsOpen I ∧ 0 ∈ I ∧ y ∈ I ∧
      ∀ u ∈ I, ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Ioo (u-b) (u+b),
        wallCollar (cutResidual WallU r) k e y f a m t := by
  obtain ⟨t0, b⟩ := r
  obtain ⟨hrs, -, hK, hball, c, j, q, d', U, F, S, -, -, -, hbank, -⟩ := hr
  obtain ⟨hside, hdf, hif, hmap, hflank, hphase, hesc0, hescy, hf0, hfy, -⟩ := hbank
  obtain ⟨-, hbound, hfl⟩ := hflank
  change t0 = (s : ℝ) at hrs
  subst hrs
  change IsCompact (b.trace s) at hK
  change b.trace s ⊆ closedBall 0 (1/2) at hball
  set V := cutResidual WallU ((s : ℝ), b) with hV
  change points V = points WallU \ b.trace s at he
  change b.grounded (Seed.flow k 0 0) (fun _ => e.sign * lam k) s M at hg
  change MapsTo f IGBlueprint.H (points V) at hmap
  have hBU : b.trace s ⊆ points WallU := by
    intro z hz
    rw [points_aroundI]
    have h1 : ‖z‖ ≤ 1/2 := mem_closedBall_zero_iff.1 (hball hz)
    have h2 := (abs_le.1 ((abs_im_le_norm z).trans h1)).1
    show 0 < (z + I).im
    simp only [add_im, I_im]
    linarith
  have hIU : -I ∉ points WallU := by
    rw [points_aroundI]
    intro h
    have h' : 0 < (-I + I : ℂ).im := h
    simp at h'
  have hU : Greenian WallU := by
    refine ⟨⟨0, ?_⟩, ?_⟩
    · rw [points_aroundI]
      show 0 < ((0:ℂ) + I).im
      simp
    · exact N30_2Around.zbAdmissible_translate I RefTail.hWin_adm points_aroundI
  have hmW : Harmonic (points WallU) (fun _ => e.sign * lam k) :=
    fun _ _ => InnerProductSpace.harmonicAt_const _
  have hηs : b.η s ∈ b.trace s := mem_insert_of_mem _ ⟨s, le_refl (s:ℝ), rfl⟩
  obtain ⟨g, hgh, hgr, hg0, hgy⟩ := BothGrounded (A := V) hU hmW he hK hBU hg hdf hif hmap
    hesc0 hescy hηs hIU hf0 hfy
  have hAU : V ≤ WallU := by
    intro z hz
    have h : z ∈ points WallU \ b.trace s := he ▸ hz
    exact h.1
  have heq : EqOn g m (points V) := harmonic_rep_unique hAU hgh hm hgr hp
  have hfun : ∀ z ∈ IGBlueprint.H, g (f z) = m (f z) := fun z hz => heq (hmap hz)
  have hg0' : ∀ᶠ t : ℝ in 𝓝 0, Tendsto (fun z => m (f z) - b.mean (Seed.flow k 0 0) s (f z))
      (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0) :=
    hg0.mono fun t ht => ht.congr' (eventually_of_mem self_mem_nhdsWithin fun z hz => by
      rw [hfun z hz])
  have hgy' : ∀ᶠ t : ℝ in 𝓝 y, Tendsto (fun z => m (f z) - e.sign * lam k)
      (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0) :=
    hgy.mono fun t ht => ht.congr' (eventually_of_mem self_mem_nhdsWithin fun z hz => by
      rw [hfun z hz])
  have hn : ((e.select (-1) 1 : ℤ) : ℝ) = e.sign := by
    cases e <;> simp [Side.select, Side.sign]
  have ha : ∀ᶠ t : ℝ in 𝓝 y, Tendsto a (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (e.sign * fullTurn)) :=
    hphase.mono fun t ht => by rwa [hn] at ht
  refine ⟨TransferBound hg0' hbound, ?_⟩
  have hfl' := TransferFlanks hg0' hfl
  have hP0 : ∀ᶠ t : ℝ in 𝓝 0, wallCollar V k e y f a m t :=
    hesc0.and (StartLimit hside hfl')
  have hPy : ∀ᶠ t : ℝ in 𝓝 y, wallCollar V k e y f a m t :=
    hescy.and (EndLimit hside hk (TransferReceiver hgy') ha)
  exact CollarIntervals hP0 hPy

end IGBlueprint.Lib.N27_1.Q025
