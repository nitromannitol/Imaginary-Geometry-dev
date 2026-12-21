import IGBlueprint.Lib.N28_2TrialClockGlue
import IGBlueprint.Lib.N21_3Kern
import QuantumZipper.Proofs.Complex.KernelBasic

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_3

/-- The independently normalized capacity maps of successively
larger compact trial prefixes agree on their common times. The
actual normalized exterior maps determine the physical capacity
from the common image hull, without a future path or an arbitrary
choice of clocks. -/
theorem compatible_mapped_prefix_clocks {C W : Window} {b γ d : Ray}
    (hC : Exhausts C (exhauster C)) (hW : Exhausts W (exhauster W))
    (hb : Ray.consistent (exhauster C) b) (hγ : Ray.consistent (exhauster W) γ)
    (hg : ∀ n,(b n).geometricTo (Ray.endTime C b n))
    (hγg : ∀ n,(γ n).geometricTo (Ray.endTime W γ n))
    (t : ℕ→ℝ) (σ : ℕ→ℝ≃oℝ)
    (hPrefix : ∀ n,∃ m,t n≤Ray.endTime W γ m ∧ d n=(γ m).absolute (t n))
    (hCut : ∀ n,σ n (Ray.endTime C b n)=t n)
    (F : ℂ→ℂ) (hF0 : F 0=0)
    (hMap : ∀ n u,u≤Ray.endTime C b n → (d n).η (σ n u)=F ((b n).η u)) :
    (∀ n m u,u≤Ray.endTime C b n → u≤Ray.endTime C b m → σ n u=σ m u) ∧
    StrictMono t ∧
    (∀ n,(d n).trace (t n)=F '' (b n).trace (Ray.endTime C b n)) ∧
    (∀ n u,u≤Ray.endTime C b n →
      Ray.live W γ (σ n u) ∧ (Ray.atClock W γ (σ n u)).η (σ n u)=F ((b n).η u)) := by
  have hMonC : Monotone (fun n=>points (exhauster C n)) :=
    monotone_nat_of_le_succ fun n=>subset_closure.trans (hC.1 n).2.2
  have hMonW (n : ℕ) : points (exhauster W n)⊆points (exhauster W (n+1)) :=
    subset_closure.trans (hW.1 n).2.2
  have hd (n : ℕ) : (d n).geometricTo (t n) := by
    obtain ⟨m,hm,hEq⟩ := hPrefix n
    rw [hEq]
    exact N30_1PastGeometry.geometricTo_absolute (hγg m) hm
  have hTrace (n : ℕ) (u : ℝ) (hu : u≤Ray.endTime C b n) :
      (d n).trace (σ n u)=F '' (b n).trace u := by
    rw [PlaneRay.trace,PlaneRay.trace,image_insert,hF0,image_image]
    ext z
    simp only [mem_insert_iff,mem_image,mem_Iic,Function.comp_apply]
    constructor
    · rintro (rfl|⟨v,hv,rfl⟩)
      · exact Or.inl rfl
      · have hs : (σ n).symm v≤u := by
          rw [←(σ n).symm_apply_apply u]
          exact (σ n).symm.monotone hv
        exact Or.inr ⟨(σ n).symm v,hs,by
          have h := hMap n ((σ n).symm v) (hs.trans hu)
          rw [(σ n).apply_symm_apply] at h
          exact h.symm⟩
    · rintro (rfl|⟨v,hv,rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨σ n v,(σ n).monotone hv,hMap n v (hv.trans hu)⟩
  have hAgree (n m : ℕ) (u : ℝ) (hn : u≤Ray.endTime C b n) (hm : u≤Ray.endTime C b m) :
      σ n u=σ m u := by
    let k := max n m
    have h₁ := (absolute_exit_prefix (fun n=>hMonC (Nat.le_succ n)) hb (le_max_left n m)).2
    have h₂ := (absolute_exit_prefix (fun n=>hMonC (Nat.le_succ n)) hb (le_max_right n m)).2
    have hRef : (b n).trace u=(b m).trace u := by
      rw [h₁,h₂,N22_1.trace_absolute,min_eq_right hn,N22_1.trace_absolute,min_eq_right hm]
    have hEq : (d n).trace (σ n u)=(d m).trace (σ m u) := by
      rw [hTrace n u hn,hTrace m u hm,hRef]
    have h₁ := (((hd n).2.2.2 (σ n u) (by rw [←hCut];exact (σ n).monotone hn)).2.1).1
    have h₂ := (((hd m).2.2.2 (σ m u) (by rw [←hCut];exact (σ m).monotone hm)).2.1).1
    have h0 : (0:ℂ)∈(d n).trace (σ n u) := zero_mem_trace _ _
    have h0' : (0:ℂ)∈(d m).trace (σ m u) := zero_mem_trace _ _
    have hImgs : recipChart ((d n).inv (σ n u)) '' D=recipChart ((d m).inv (σ m u)) '' D := by
      rw [image_recipChart h₁ h0,image_recipChart h₂ h0',hEq]
    have hZero : recipChart ((d n).inv (σ n u)) 0=recipChart ((d m).inv (σ m u)) 0 := by
      rw [recipChart_zero h₁,recipChart_zero h₂]
    have hEqual := QuantumZipper.CA.Kernel.eqOn_of_image_eq_of_deriv_pos
      (differentiableOn_recipChart h₁ h0) (injOn_recipChart h₁ h0)
      (differentiableOn_recipChart h₂ h0') (injOn_recipChart h₂ h0')
      hImgs hZero (deriv_recipChart_pos h₁) (deriv_recipChart_pos h₂)
    have hDer := hEqual.deriv isOpen_ball (mem_ball_self one_pos)
    rw [h₁.2.2,h₂.2.2] at hDer
    exact neg_injective (Real.exp_injective (Complex.ofReal_injective hDer))
  have hτ : StrictMono (Ray.endTime C b) :=
    strictMono_nat_of_lt_succ (exitTime_strict_next hC hb hg)
  have ht : StrictMono t := by
    intro n m hnm
    rw [←hCut n,←hCut m,hAgree n m _ le_rfl (hτ hnm).le]
    exact (σ m).strictMono (hτ hnm)
  refine ⟨hAgree,ht,fun n=>by rw [←hCut n];exact hTrace n _ le_rfl,?_⟩
  intro n u hu
  obtain ⟨m,hm,hEq⟩ := hPrefix n
  have hσu : σ n u≤t n := by rw [←hCut];exact (σ n).monotone hu
  refine ⟨⟨m,hσu.trans hm⟩,?_⟩
  rw [selected_absolute_exit hMonW hγ (hσu.trans hm)]
  have h := hMap n u hu
  rw [hEq] at h
  simpa [PlaneRay.absolute,min_eq_right hσu] using h

end IGBlueprint.Lib.N28_2
