import IGBlueprint.Lib.N49_5FinPrU

/-!
# Node 49.5, `ProdStep`: the cells of a near target, read over the fixed one

`exists_tr`: the moved chart is valid. `near_law`: the conditional product at a near target gives the laws of the cells over the fixed target and their
independence.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField)

variable {K : ℝ} {w : Word} {u v : ℂ} {η : ℝ} {Z Z' : BankPair} {C : Chamber} {d : RoundCell}

/-- The position of a disk with respect to two near targets. -/
structure Po (u v : ℂ) (η : ℝ) (Z Z' : BankPair) (C : Chamber) : Prop where
  cmp : Cmp u v η
  back : Near v u (η / 2)
  disk : C ∈ Z.disks
  arc : ∀ s, N57_2Fin.Arc0 (Z s)
  fin : ∀ s, (Z s).finish = pole
  half : C.U ⊆ half
  reg : closure C.U ⊆ Reg (2 * η)
  disk' : C.image (mv u v) ∈ Z'.disks
  arcs : ∀ s, (Z.across C s).map (mv u v) = Z'.across (C.image (mv u v)) s
  sec : Sec u v Z Z' C
  inj' : InjOn (coverDisk v) (C.image (mv u v)).U

theorem Po.tr (h : Po u v η Z Z' C) (hd : d.coverValid K w v Z' (C.image (mv u v))) {ρ : ℝ} (hρ : 0 < ρ) : Tr K w u v η ρ Z Z' C d :=
  ⟨h.cmp, h.back, h.disk, fun s => ⟨(h.arc s).simple, h.fin s⟩, h.half, h.reg, h.arcs, hd, hρ⟩

/-- **The moved chart is valid.** -/
theorem exists_tr (hK : 0 < K) (h : Po u v η Z Z' C) (hd : d.coverValid K w v Z' (C.image (mv u v))) :
    ∃ ρ, ∃ _ : Tr K w u v η ρ Z Z' C d, (trc u v ρ d).coverValid K w u Z C := by
  have h1 := h.tr hd one_pos
  have ho : IsOpen C.U := h1.strip.1.1.1.2.1.1
  have hne : C.U.Nonempty := by
    rw [← h1.strip.1.1.1.2.2.1.image_eq]
    exact ⟨_, _, ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp, rfl⟩, rfl⟩
  have hp := N47_2FinLaw.first_mem ho hne fun hp => N17_2Comp.pole_not_mem_half (h.half hp)
  set p := pt (planeList (sInf {i | pt (planeList i) ∈ C.U})) with hpd
  obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := h1.strip'.1.1.1.2.2.1.surjOn (⟨p, hp, rfl⟩ : mv u v p ∈ (C.image (mv u v)).U)
  have hρ : 0 < ‖z‖ := norm_pos_iff.2 (N59_2Fin.ne_zero_of_H hz)
  have t := h.tr hd hρ
  refine ⟨‖z‖, t, t.fits, ?_, t.ground h.sec, t.inh hK, t.lift_new⟩
  have hz' := N47_2FinLaw.dil_memH (inv_pos.2 hρ) hz
  refine ⟨_, hz', ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hρ.ne']
  · show mv v u (d.f (pt ((‖z‖ : ℂ) * (((‖z‖⁻¹ : ℝ) : ℂ) * z)))) = p
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hρ.ne', Complex.ofReal_one, one_mul, e, h1.inv (subset_closure hp)]

theorem Po.image_back (h : Po u v η Z Z' C) (hd : d.coverValid K w v Z' (C.image (mv u v))) : (C.image (mv u v)).image (mv v u) = C := by
  have t := h.tr hd one_pos
  have hs := t.strip
  have hle : C.leave ∈ closure C.U := by rw [(N38_1Fin.frontier_strip hs).2.1]; exact ⟨pt 0, N17_2Chart.pt_zero_mem, hs.1.2.1⟩
  have hen : C.enter ∈ closure C.U := by rw [(N38_1Fin.frontier_strip hs).2.1]; exact ⟨pole, N17_2Chart.pole_mem, hs.1.2.2⟩
  have hU : mv v u '' (mv u v '' C.U) = C.U := by
    rw [image_image]; exact (image_congr fun x hx => t.inv (subset_closure hx)).trans (image_id' _)
  show (⟨mv v u '' (mv u v '' C.U), mv v u (mv u v C.enter), mv v u (mv u v C.leave)⟩ : Chamber) = C
  rw [hU, t.inv hen, t.inv hle]

/-- **The product at a near target**, read over the fixed target. -/
theorem near_law (hK : 4 < K) {J : Measure HField} {d : Chamber → RoundCell} (hG : N57_2Fin.coverGraphs K w v Z' d J) {S : Set Chamber}
    (hS : ∀ C ∈ S, Po u v η Z Z' C) {D : Chamber → RoundCell} (hD : ∀ C ∈ S, (D C).coverValid K w u Z C) :
    (∀ C ∈ S, Gk K J (D C) u fun g => ((C.image (mv u v)).piece (N56_9Fin.fullLift K w v g)).map (mv v u)) ∧
      iIndepFun (fun C : S => (D C.1).coverField K u) J := by
  have hK0 : 0 < K := by linarith
  obtain ⟨⟨h1, h2⟩, -, h3, -⟩ := hG
  have key : ∀ C : S, ∃ ρ, ∃ t : Tr K w u v η ρ Z Z' C.1 (d (C.1.image (mv u v))), (trc u v ρ (d (C.1.image (mv u v)))).coverValid K w u Z C.1 :=
    fun C => exists_tr hK0 (hS C.1 C.2) (h1 _ (hS C.1 C.2).disk').1
  choose ρ t hval using key
  have hu : ∀ C : S, u ∈ H := fun C => (hS C.1 C.2).cmp.hu
  have hf : ∀ (C : S) (g : HField), (D C.1).coverField K u g = dilField (t C).pos ((d (C.1.image (mv u v))).coverField K v g) := fun C g => by
    have p := hS C.1 C.2
    rw [(t C).field p.inj' g, N47_2FinLaw.dil_back (t C).pos]
    exact ((N57_2Fin.cell_uniq (hval C) (hD C.1 C.2) p.half p.arc p.disk).2 g).symm
  refine ⟨fun C hC => ?_, ?_⟩
  · have p := hS C hC
    have g1 : Gk K J (d (C.image (mv u v))) v fun g => (C.image (mv u v)).piece (N56_9Fin.fullLift K w v g) :=
      ⟨(h1 _ p.disk').2, h3.mono fun g hg => hg _ p.disk'⟩
    have g2 := (t ⟨C, hC⟩).good hK p.inj' g1 (Y' := fun g => ((C.image (mv u v)).piece (N56_9Fin.fullLift K w v g)).map (mv v u)) (ae_of_all _ fun _ => rfl)
    exact g2.same hK p.cmp.hu (hval ⟨C, hC⟩) (hD C hC) p.half p.arc p.disk
  · let e : S → Z'.disks := fun C => ⟨C.1.image (mv u v), (hS C.1 C.2).disk'⟩
    have he : Function.Injective e := fun C C' h => by
      have h4 : C.1.image (mv u v) = C'.1.image (mv u v) := congrArg Subtype.val h
      have h5 := (hS C.1 C.2).image_back (h1 _ (hS C.1 C.2).disk').1
      have h6 := (hS C'.1 C'.2).image_back (h1 _ (hS C'.1 C'.2).disk').1
      exact Subtype.ext (by rw [← h5, h4, h6])
    have h7 := (h2.precomp he).comp (fun C => dilField (t C).pos) fun C => measurable_dilField _
    have e2 : (fun C : S => (D C.1).coverField K u) = fun C : S => dilField (t C).pos ∘ (d (e C).1).coverField K v := funext fun C => funext fun g => hf C g
    rw [e2]; exact h7

end IGBlueprint.Lib.N49_5Fin
