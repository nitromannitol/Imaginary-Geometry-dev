import IGBlueprint.Lib.N34_3_NoiseGlue
import IGBlueprint.Lib.N34_3_PlainShift
import IGBlueprint.Lib.N34_4NoiseCenter
import IGBlueprint.Lib.N34_4MarkLensSample
import IGBlueprint.Lib.N34_4MarkMeasurable
import IGBlueprint.Lib.N34_4MarkEvent
import IGBlueprint.Lib.N34_4NoiseSplit

/-!
# The noise of the right disk of node 34.4

`bandNoise`, for `2 < k < 4`: given the walls, the other side and the field off the
disk, the field on the right disk at `w` has the plain dual law. Two inputs are not
proved here and are written out as hypotheses: `hpocket`, that the pocket of the second
ray at the mark reads the right disk, and `hjoint`, the joint characteristic function of
the walls, the field off the disk and a test in the disk (`DiskJointAt`). The statements
of the nodes 28.3, 29.7, 29.8 and 32.2 are hypotheses too.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N34_3 (fp rayA rayB fieldS leftPocketSteps rightEvent rightLens)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The part of the node 29.7 that the side of the mark uses. -/
theorem banks_of (h29_7 : type_of% @IGBlueprint.n29_7) : Banks29 :=
  fun p P θ h γ hg hq hc hθ => (h29_7 p P θ h γ hg hq hc hθ).2.1

/-- The part of the node 29.8 that the pocket and the side of the mark use. -/
theorem graphs_of (h29_8 : type_of% @IGBlueprint.n29_8) : Graphs29 :=
  fun k α β P θ γ hk ha hl ho hr h hc => ((h29_8 k α β P θ γ hk ha hl ho hr).1 h hc).2

/-- The disk field is independent of the walls and the field off the disk. -/
theorem noise_given (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : ∀ (k α β : ℝ), flowing k → -chi k < α →
      let p := Seed.flow k α β
      p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
      ∀ U m, properData U m → ProperGraph p U m ∧
        ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U)
    (h29_7 : type_of% @IGBlueprint.n29_7)
    (h29_8 : type_of% @IGBlueprint.n29_8)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (w : ℂ)
    (hb : let c := ordinaryContour k ∘ h
          let d := wallData L R
          let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
          let l := fun x => diskAt k (d x) .right (w-z)
          let B := fun x => (l x).chartCode
          Recovers J d B)
    (h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered)
    (hpocket : ∀ (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray), Marked k P z h L R H γ → w ≠ z →
      (∀ᵐ a ∂P.map (rayA γ), ∃ f : Lens, f.based (fp k) (π/2) a ∧ f.scaled ∧
        w-z ∈ f.physical) →
      ∀ Φ : Ray × Ray × PlaneField → Curve × HField, Read P k (markLens k (w-z)) γ H Φ →
      ∃ q : Ray × Curve → Pocket, Measurable q ∧
        (∀ᵐ y ∂rayChordLaw P k γ H Φ, (q y).ofChord y.2 ∧ (q y).side = .left) ∧
        ∀ᵐ x ∂rightEvent k P z h w,
          (rightLens k z w L R x).unsigned k z (wallSection k L h x) =
            shift (pocketP k γ H Φ q x) (π*chi k/2))
    (hjoint : AEMeasurable (fun x => (rightLens k z w L R x).unsigned k z (wallSection k L h x))
        (rightEvent k P z h w) →
      (∀ᵐ x ∂P, Disjoint (points ((ordinaryContour k (h x)).openSide z .left))
        (points ((ordinaryContour k (h x)).openSide z .right))) →
      DiskJointAt k P z h L R w) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    let F := fun x => (l x).unsigned k z (wallSection k L h x)
    Given J (fun x => (d x, offDisk (l x) z (wallSection k L h x))) F
      (fun _ => (plainHeights (dual k)).law) := by
  intro c d J l F
  by_cases hJ : J = 0
  · rw [hJ]
    refine ⟨aemeasurable_zero_measure, aemeasurable_zero_measure, aemeasurable_const, ?_,
      fun A B _ _ => by simp⟩
    simp
  have hflow : flowing k := ⟨by linarith, hu⟩
  have hw : w ≠ z := by
    intro hwz
    refine hJ (Measure.restrict_eq_zero.2 ?_)
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hg] with x hx hm
    have hm' : w ∈ points ((ordinaryContour k (h x)).openSide z .right) := hm
    obtain ⟨u, _, hu'⟩ := (hx .right).1.surjOn hm'
    apply Complex.exp_ne_zero u
    have : Complex.exp u + z = z := hu'.trans hwz
    simpa using this
  obtain ⟨H, γ, hc, hae⟩ := center k P z h L R h28_3 (by linarith) hu hp hl hr
  have S : Marked k P z h L R H γ := ⟨hflow, hp, hl, hr, hc, hae, hg⟩
  have hm := mark_lens k P z h L R H γ S h29_7 w hw
  obtain ⟨Φ, hΦ⟩ := mark_measurable k P z h L R H γ S h29_7 h29_8 w hw hm
  have hlens : ∀ᵐ a ∂P.map (rayA γ), (markLens k (w-z) a).based (fp k) (π/2) a ∧
      (markLens k (w-z) a).scaled := by
    filter_upwards [hm] with x hx
    have := Classical.epsilon_spec hx
    exact ⟨this.1, this.2.1⟩
  obtain ⟨q, hq, hof, hF⟩ := hpocket H γ S hw hm Φ hΦ
  obtain ⟨E, hE, hev⟩ := mark_event k P z h L R H γ S (banks_of @h29_7) (graphs_of @h29_8) w hw hm Φ hΦ
  have hN := pocket_noise k P H γ hflow hp hc
    (graphs_of @h29_8)
    (markLens k (w-z)) hlens Φ hΦ 0
    (fun _ => q) (fun _ => hq) (by filter_upwards [hof] with y hy _; exact hy.1)
    (by filter_upwards [hof] with y hy; exact hy.2)
    (ae_of_all _ fun y i j _ => Subsingleton.elim (α := Fin 1) i j)
  obtain ⟨hΨ, hlaw⟩ := IGBlueprint.Lib.N34_3.pocket_plain_shift k hflow.1
  have h1 := IGBlueprint.Lib.N34_3.given_glue hN
    (s := {x | w ∈ points ((c x).openSide z .right)})
    (E := (fun y : Ray × Curve × (Fin 0 → HField) => (y.1, y.2.1)) ⁻¹' E)
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) hE) hev
    (Φ := fun _ => ()) measurable_const (Ψ := fun g => shift g (π*chi k/2)) hΨ
    (G₁ := fun _ => ()) (ae_of_all _ fun _ => rfl) (F₁ := F) hF
  have hlaw' : (leftPocketSteps k).law.map (fun g => shift g (π*chi k/2)) =
      (plainHeights (dual k)).law := hlaw
  rw [hlaw'] at h1
  have hFm : AEMeasurable F J := h1.2.1
  refine noise_split k P z h L R hflow hp hl hr hg hs w hb hFm ?_ h32_2 (hjoint hFm)
  refine Measure.ext fun B hB => ?_
  have h2 := h1.2.2.2.2 univ B .univ hB
  rw [Measure.smul_apply, smul_eq_mul, mul_comm]
  change J.map F B = (plainHeights (dual k)).law B * J univ
  rw [Measure.map_apply_of_aemeasurable hFm hB, show J univ =
    P {x | w ∈ points ((c x).openSide z .right)} from Measure.restrict_apply_univ _]
  simp only [mem_univ, true_and, preimage_univ, Measure.restrict_univ, setLIntegral_const] at h2
  exact h2

/-- `bandNoise` of node 34.4. -/
theorem bandNoise (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : ∀ (k α β : ℝ), flowing k → -chi k < α →
      let p := Seed.flow k α β
      p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
      ∀ U m, properData U m → ProperGraph p U m ∧
        ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U)
    (h29_7 : type_of% @IGBlueprint.n29_7)
    (h29_8 : type_of% @IGBlueprint.n29_8)
    (h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (hs : wallSplit P (wallData L R) (wallSection k L h) (ordinaryContour k ∘ h) z)
    (w : ℂ)
    (hb : let c := ordinaryContour k ∘ h
          let d := wallData L R
          let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
          let l := fun x => diskAt k (d x) .right (w-z)
          let B := fun x => (l x).chartCode
          Recovers J d B)
    (hpocket : ∀ (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray), Marked k P z h L R H γ → w ≠ z →
      (∀ᵐ a ∂P.map (rayA γ), ∃ f : Lens, f.based (fp k) (π/2) a ∧ f.scaled ∧
        w-z ∈ f.physical) →
      ∀ Φ : Ray × Ray × PlaneField → Curve × HField, Read P k (markLens k (w-z)) γ H Φ →
      ∃ q : Ray × Curve → Pocket, Measurable q ∧
        (∀ᵐ y ∂rayChordLaw P k γ H Φ, (q y).ofChord y.2 ∧ (q y).side = .left) ∧
        ∀ᵐ x ∂rightEvent k P z h w,
          (rightLens k z w L R x).unsigned k z (wallSection k L h x) =
            shift (pocketP k γ H Φ q x) (π*chi k/2))
    (hjoint : AEMeasurable (fun x => (rightLens k z w L R x).unsigned k z (wallSection k L h x))
        (rightEvent k P z h w) →
      (∀ᵐ x ∂P, Disjoint (points ((ordinaryContour k (h x)).openSide z .left))
        (points ((ordinaryContour k (h x)).openSide z .right))) →
      DiskJointAt k P z h L R w) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    let F := fun x => (l x).unsigned k z (wallSection k L h x)
    Given J (fun x => (d x,(c x).side z .left,offDisk (l x) z (wallSection k L h x))) F
      (fun _ => (plainHeights (dual k)).law) := by
  intro c d J l F
  have h1 := noise_given k P z h L R h28_3 h29_7 h29_8 hk hu hp hl hr hg hs w hb h32_2
    hpocket hjoint
  have hflow : flowing k := ⟨by linarith, hu⟩
  have harea := ae_atArea k hflow P z h L (π/2) h32_2 hl
  have hsep := right_disk_sep k P z h L R harea hg (hs.1 .right) w
  obtain ⟨f, hf, hae⟩ := side_off k P z h L R hs J
    Measure.restrict_le_self.absolutelyContinuous l hsep
  refine IGBlueprint.Lib.N34_3.given_const_comp h1 (g := fun q => (q.1, f q, q.2))
    (measurable_fst.prodMk (hf.prodMk measurable_snd)) ?_
  filter_upwards [hae] with x hx
  change (d x, (c x).side z .left, _) = (d x, f _, _)
  exact congrArg (fun a => (d x, a, offDisk (l x) z (wallSection k L h x))) hx

end IGBlueprint.Lib.N34_4
