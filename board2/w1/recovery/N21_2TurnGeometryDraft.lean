import IGBlueprint.Lib.N21_2RadialTurn
import IGBlueprint.Lib.N21_3Third

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N20_1R

theorem radial_reciprocal_shift (p : Seed) (hp : p.good) {w v : ℝ}
    (h : w-v∈Icc 0 (2*π)) (c : ℝ) :
    (radial p.q (-p.μ) (CircleWord.reciprocal w v p.ρ)).map (turnRadial c)=
      radial p.q (-p.μ) (CircleWord.reciprocal (w+c) (v+c) p.ρ) := by
  have h₁ := N21_3.radialLaw_reciprocal p hp h
  have h₂ : w+c-(v+c)∈Icc 0 (2*π) := by rwa [show w+c-(v+c)=w-v by ring]
  exact N21_1Pair.radialLaw_unique hp.1 (turnRadial_radialLaw (k:=1) h₁) (N21_3.radialLaw_reciprocal p hp h₂)

theorem turnRadial_cis (r : Radial) (k : ℤ) (u : ℝ≥0) :
    cis ((turnRadial (2*π*k) r).W u)=cis (r.W u) := by
  simp only [turnRadial,cis_add,cis_int,mul_one]

theorem turnRadial_diskSol (r : Radial) (k : ℤ) (t : ℝ≥0) (z : ℂ) :
    DiskSol (turnRadial (2*π*k) r).W t z=DiskSol r.W t z := by
  funext y
  unfold DiskSol
  have he (u : ℝ) : cis (-(turnRadial (2*π*k) r).W u.toNNReal)=cis (-r.W u.toNNReal) := by
    rw [show -(turnRadial (2*π*k) r).W u.toNNReal=-r.W u.toNNReal+2*π*(-k:ℤ) by simp [turnRadial];ring,cis_add,cis_int,mul_one]
  simp only [he]

theorem turnRadial_dom (r : Radial) (k : ℤ) (t : ℝ≥0) :
    (turnRadial (2*π*k) r).dom t=r.dom t := by
  ext z
  simp only [Radial.dom,radialDomain,mem_setOf_eq,turnRadial_diskSol]

theorem turnRadial_g (r : Radial) (k : ℤ) (t : ℝ≥0) :
    (turnRadial (2*π*k) r).g t=r.g t := by
  funext z
  simp only [Radial.g,radialMap,turnRadial_diskSol]

theorem turnRadial_inv (r : Radial) (k : ℤ) (t : ℝ≥0) :
    (turnRadial (2*π*k) r).inv t=r.inv t := by
  funext z
  unfold Radial.inv radialInv
  change (if z∈D then _ else _)=_
  have hd := turnRadial_dom r k t
  have hg := turnRadial_g r k t
  unfold Radial.dom at hd
  unfold Radial.g at hg
  rw [hd,hg]

theorem turnRadial_residual (r : Radial) (k : ℤ) (t : ℝ≥0) :
    (turnRadial (2*π*k) r).residual t=r.residual t := by
  have ht : (turnRadial (2*π*k) r).tip=r.tip := by
    funext u
    change (turnRadial (2*π*k) r).inv u (cis ((turnRadial (2*π*k) r).W u))=r.inv u (cis (r.W u))
    rw [turnRadial_inv,turnRadial_cis]
  simp only [Radial.residual,Radial.trace,ht]

theorem turnRadial_poisson (r : Radial) (k : ℤ) (t : ℝ≥0) :
    (turnRadial (2*π*k) r).poisson t=r.poisson t := by
  funext z
  unfold Radial.poisson
  rw [turnRadial_dom,turnRadial_g]
  have he : cis (-(turnRadial (2*π*k) r).W t)=cis (-r.W t) := by
    rw [show -(turnRadial (2*π*k) r).W t=-r.W t+2*π*(-k:ℤ) by simp [turnRadial];ring,cis_add,cis_int,mul_one]
  rw [he]

theorem turnRadial_innovation (r : Radial) (w v ρ q b c : ℝ) (t : ℝ≥0) :
    (turnRadial c r).innovation (CircleWord.reciprocal (w+c) (v+c) ρ) q b t=
      r.innovation (CircleWord.reciprocal w v ρ) q b t := by
  have hg : (turnRadial c r).gap (CircleWord.reciprocal (w+c) (v+c) ρ) ⟨0,by simp [CircleWord.reciprocal]⟩=
      r.gap (CircleWord.reciprocal w v ρ) ⟨0,by simp [CircleWord.reciprocal]⟩ := by
    funext u
    simp [Radial.gap,CircleWord.offset,CircleWord.turns,CircleWord.reciprocal,turnRadial,Sh]
    ring
  unfold Radial.innovation
  change ((turnRadial c r).W t-(w+c)+(∑ i : Fin 1,ρ*cotInt ((turnRadial c r).gap (CircleWord.reciprocal (w+c) (v+c) ρ) i) t)/2)/Real.sqrt q-b*t=
    (r.W t-w+(∑ i : Fin 1,ρ*cotInt (r.gap (CircleWord.reciprocal w v ρ) i) t)/2)/Real.sqrt q-b*t
  rw [Fin.sum_univ_one,Fin.sum_univ_one]
  change (r.W t+c-(w+c)+ρ*cotInt ((turnRadial c r).gap (CircleWord.reciprocal (w+c) (v+c) ρ) ⟨0,by simp [CircleWord.reciprocal]⟩) t/2)/Real.sqrt q-b*t=
    (r.W t-w+ρ*cotInt (r.gap (CircleWord.reciprocal w v ρ) ⟨0,by simp [CircleWord.reciprocal]⟩) t/2)/Real.sqrt q-b*t
  rw [hg]
  ring

end IGBlueprint.Lib.N21_2
