import IGBlueprint.Lib.N5_3LiftRoundChart
import IGBlueprint.Lib.N5_3PairCellGeometry
import IGBlueprint.Lib.N4_5J

set_option autoImplicit false
noncomputable section
open Set Topology Complex Metric
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N4_5D N6_6Region
open QuantumZipper.CA (cayley cayleyInv)

def sphereRound (z : Sph) : ℂ := 1 - 2*Complex.I*Tsph z

theorem sphereRound_pt (z : ℂ) (hz : z+Complex.I ≠ 0) :
    sphereRound (pt z) = cayley z := by
  unfold sphereRound cayley
  rw [Tsph_pt]
  field_simp [hz]
  ring

theorem sphereRound_pole : sphereRound pole = 1 := by simp [sphereRound,Tsph_pole]

theorem sphereRound_zero : sphereRound (pt 0) = -1 := by
  rw [sphereRound_pt 0 (by simp [Complex.I_ne_zero])]
  simp [cayley,Complex.I_ne_zero]

theorem sphereRound_cont : ContinuousOn sphereRound (closure half) := by
  intro z hz
  exact (continuousAt_const.sub ((continuousAt_const.mul_const Complex.I).mul (continuousAt_Tsph hz))).continuousWithinAt

theorem sphereRound_inj : InjOn sphereRound (closure half) := by
  intro z hz w hw he
  apply Tsph_inj hz hw
  apply mul_left_cancel₀ (show (2:ℂ)*Complex.I ≠ 0 by simp [Complex.I_ne_zero])
  unfold sphereRound at he
  linear_combination -he

theorem sphereRound_image_half : sphereRound '' half = ball (0 : ℂ) 1 := by
  ext z
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    rw [sphereRound_pt w (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hw.le)]
    exact QuantumZipper.CA.cayley_mem_ball hw
  · intro hz
    have hw := QuantumZipper.CA.cayleyInv_mem_H hz
    refine ⟨pt (cayleyInv z),⟨cayleyInv z,hw,rfl⟩,?_⟩
    rw [sphereRound_pt _ (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hw.le)]
    exact QuantumZipper.CA.cayley_cayleyInv (fun h => by simpa [h] using hz)

theorem sphereRound_image_closed : sphereRound '' closure half = closedBall (0 : ℂ) 1 := by
  rw [←closure_ball (0 : ℂ) (show (1 : ℝ) ≠ 0 by norm_num),←sphereRound_image_half]
  exact Subset.antisymm sphereRound_cont.image_closure
    (closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image_of_continuousOn sphereRound_cont).isClosed)

def roundSphere (z : ℂ) : Sph := Classical.epsilon (fun w : Sph => w ∈ closure half ∧ sphereRound w = z)

theorem roundSphere_at {z : Sph} (hz : z ∈ closure half) :
    roundSphere (sphereRound z) = z := by
  have hs := Classical.epsilon_spec (show ∃ w ∈ closure half, sphereRound w = sphereRound z from ⟨z,hz,rfl⟩)
  exact sphereRound_inj hs.1 hz hs.2

theorem roundSphere_closed {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    roundSphere z ∈ closure half ∧ sphereRound (roundSphere z) = z := by
  rw [←sphereRound_image_closed] at hz
  exact Classical.epsilon_spec hz

theorem roundSphere_cont : ContinuousOn roundSphere (closedBall (0 : ℂ) 1) := by
  rw [←sphereRound_image_closed,continuousOn_iff_isClosed]
  intro t ht
  refine ⟨sphereRound '' (closure half ∩ t), ((isClosed_closure.isCompact.inter_right ht).image_of_continuousOn
      (sphereRound_cont.mono inter_subset_left)).isClosed,?_⟩
  ext z
  simp only [mem_inter_iff,mem_preimage]
  constructor
  · rintro ⟨hzt,hz⟩
    have h := roundSphere_closed (sphereRound_image_closed ▸ hz)
    exact ⟨⟨_,⟨h.1,hzt⟩,h.2⟩,hz⟩
  · rintro ⟨⟨x,⟨hx,hxt⟩,rfl⟩,hz⟩
    exact ⟨by rw [roundSphere_at hx]; exact hxt,hz⟩

theorem roundSphere_inside {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    roundSphere z = pt (cayleyInv z) := by
  have hw := QuantumZipper.CA.cayleyInv_mem_H hz
  have he : sphereRound (pt (cayleyInv z)) = z := by
    rw [sphereRound_pt _ (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hw.le)]
    exact QuantumZipper.CA.cayley_cayleyInv (fun h => by simpa [h] using hz)
  exact (congrArg roundSphere he).symm.trans (roundSphere_at (subset_closure ⟨_,hw,rfl⟩))

def roundPocket (p : Pocket) (z : ℂ) : ℂ := sphereRound (p.chart (roundSphere z))

theorem roundPocket_facts {c : Curve} {p : Pocket} (hp : p.ofChord c) :
    ContinuousOn (roundPocket p) (closedBall (0 : ℂ) 1) ∧
    InjOn (roundPocket p) (closedBall (0 : ℂ) 1) ∧
    EqOn (roundPocket p) (cayley ∘ localCoord p.chart ∘ cayleyInv) (ball (0 : ℂ) 1) := by
  have hmap (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : p.chart (roundSphere z) ∈ closure half := by
    have hz' := (roundSphere_closed hz).1
    have he : p.chart (roundSphere z) ∈ closure (onSphere p.dom) := by
      rw [←N6_6Branch.closed_image hp]
      exact mem_image_of_mem _ hz'
    exact closure_mono ((dom_in hp).trans sdiff_subset) he
  refine ⟨sphereRound_cont.comp (hp.2.2.2.2.1.1.1.2.comp roundSphere_cont
      (fun z hz => (roundSphere_closed hz).1)) hmap,?_,?_⟩
  · intro z hz w hw he
    have h := sphereRound_inj (hmap z hz) (hmap w hw) he
    have he' := hp.2.2.2.2.1.2 (roundSphere_closed hz).1 (roundSphere_closed hw).1 h
    rw [←(roundSphere_closed hz).2,←(roundSphere_closed hw).2,he']
  · intro z hz
    rw [roundPocket,roundSphere_inside hz]
    have hw := QuantumZipper.CA.cayleyInv_mem_H hz
    have hmap' := hp.2.2.2.2.1.1.1.1.2.2.1.mapsTo (show pt (cayleyInv z) ∈ half from ⟨_,hw,rfl⟩)
    obtain ⟨u,hu,he⟩ := hmap'
    have hH := N9_8.dom_subset hp hu
    change sphereRound (p.chart (pt (cayleyInv z))) =
      cayley (value (p.chart (pt (cayleyInv z))))
    rw [←he,sphereRound_pt _ (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hH.1.le)]
    rfl

end IGBlueprint.Lib.N5_3
