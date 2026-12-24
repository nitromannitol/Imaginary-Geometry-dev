import IGBlueprint.Lib.N80_4FinCde
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Node 80.4, `FieldExtension`: chains of kernels

Taken over from the other group (`proposals/open-pieces/80.4/P37_fieldExtension.lean`); text and names unchanged.
-/

namespace IGBlueprint.Root80_4

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace Piece

open IGBlueprint.Lib.N79_1Field IGBlueprint.Lib.N79_1Cross

/-! ### Chains of kernels -/

/-- The trajectory measure of a family of kernels, started from a σ-finite initial law. -/
noncomputable def trajOf {Y : Type} [MeasurableSpace Y] (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, Y) Y)
    [∀ n, IsMarkovKernel (κ n)] (μ₀ : Measure (Π _ : Finset.Iic 0, Y)) : Measure (ℕ → Y) :=
  Kernel.traj (X := fun _ => Y) κ 0 ∘ₘ μ₀

instance {Y : Type} [MeasurableSpace Y] (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, Y) Y)
    [∀ n, IsMarkovKernel (κ n)] (μ₀ : Measure (Π _ : Finset.Iic 0, Y)) [SFinite μ₀] : SFinite (trajOf κ μ₀) := by
  unfold trajOf; infer_instance

/-- Along a trajectory measure, the next state is drawn from the kernel applied to the past. -/
theorem traj_step {Y : Type} [MeasurableSpace Y] (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, Y) Y)
    [∀ n, IsMarkovKernel (κ n)] (μ₀ : Measure (Π _ : Finset.Iic 0, Y)) [SFinite μ₀] (n : ℕ) :
    (trajOf κ μ₀).map (Preorder.frestrictLe n) ⊗ₘ κ n =
      (trajOf κ μ₀).map (fun x => (Preorder.frestrictLe n x, x (n + 1))) := by
  unfold trajOf
  rw [Measure.compProd_eq_comp_prod, Measure.map_comp _ _ (by fun_prop),
    Kernel.traj_map_frestrictLe, Measure.comp_assoc, Measure.map_comp _ _ (by fun_prop)]
  congr with x₀ : 1
  rw [Kernel.comp_apply, ← Measure.compProd_eq_comp_prod, Kernel.map_apply _ (by fun_prop),
    Kernel.partialTraj_compProd_eq_map_traj (Nat.zero_le n)]

theorem lintegral_traj_step {Y : Type} [MeasurableSpace Y] (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, Y) Y)
    [∀ n, IsMarkovKernel (κ n)] (μ₀ : Measure (Π _ : Finset.Iic 0, Y)) [SFinite μ₀] (n : ℕ)
    (F : (Π _ : Finset.Iic n, Y) × Y → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F (Preorder.frestrictLe n x, x (n + 1)) ∂trajOf κ μ₀ =
      ∫⁻ x, ∫⁻ y, F (Preorder.frestrictLe n x, y) ∂κ n (Preorder.frestrictLe n x) ∂trajOf κ μ₀ := by
  have h1 : Measurable fun x : ℕ → Y => (Preorder.frestrictLe n x, x (n + 1)) :=
    (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  have h2 : Measurable (Preorder.frestrictLe n : (ℕ → Y) → (Π _ : Finset.Iic n, Y)) :=
    Preorder.measurable_frestrictLe n
  calc ∫⁻ x, F (Preorder.frestrictLe n x, x (n + 1)) ∂trajOf κ μ₀
      = ∫⁻ z, F z ∂(trajOf κ μ₀).map (fun x => (Preorder.frestrictLe n x, x (n + 1))) :=
        (lintegral_map hF h1).symm
    _ = ∫⁻ z, F z ∂((trajOf κ μ₀).map (Preorder.frestrictLe n) ⊗ₘ κ n) := by rw [traj_step]
    _ = ∫⁻ a, ∫⁻ y, F (a, y) ∂κ n a ∂(trajOf κ μ₀).map (Preorder.frestrictLe n) :=
        Measure.lintegral_compProd hF
    _ = _ := lintegral_map (Measurable.lintegral_kernel_prod_right' hF) h2

/-- The first index of a finite trajectory. -/
def i0 (n : ℕ) : Finset.Iic n := ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩

/-- The last index of a finite trajectory. -/
def iN (n : ℕ) : Finset.Iic n := ⟨n, Finset.mem_Iic.2 le_rfl⟩

/-- The first state of a trajectory measure has the initial law. -/
theorem map_trajOf_zero {Y : Type} [MeasurableSpace Y] (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, Y) Y)
    [∀ n, IsMarkovKernel (κ n)] (μ₀ : Measure (Π _ : Finset.Iic 0, Y)) [SFinite μ₀] :
    (trajOf κ μ₀).map (fun x => x 0) = μ₀.map (fun y => y (i0 0)) := by
  have hev : Measurable fun y : (Π _ : Finset.Iic 0, Y) => y (i0 0) := measurable_pi_apply _
  have h2 : Measurable (Preorder.frestrictLe 0 : (ℕ → Y) → (Π _ : Finset.Iic 0, Y)) :=
    Preorder.measurable_frestrictLe 0
  have e : (fun x : ℕ → Y => x 0) = (fun y : (Π _ : Finset.Iic 0, Y) => y (i0 0)) ∘ Preorder.frestrictLe 0 := rfl
  have h0 : (trajOf κ μ₀).map (Preorder.frestrictLe 0) = μ₀ := by
    unfold trajOf
    rw [Measure.map_comp _ _ h2, Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  rw [e, ← Measure.map_map hev h2, h0]

section Link

variable {A : Type} [MeasurableSpace A]

/-- The pair formed by the grown cut with its masked code, and the code of the larger cut. -/
def linkMap (m : A × Code → Code) (z : Code × A) : (A × Code) × Code := ((z.2, m (z.2, z.1)), z.1)

theorem measurable_linkMap {m : A × Code → Code} (hm : Measurable m) : Measurable (linkMap m) :=
  (measurable_snd.prodMk (hm.comp (measurable_snd.prodMk measurable_fst))).prodMk measurable_fst

/-- The conditional law of the code of the larger cut, given the grown cut and its masked code. -/
noncomputable def lamK [StandardBorelSpace A] (m : A × Code → Code) (Γ : Kernel A (Code × A))
    [IsMarkovKernel Γ] : Kernel (A × (A × Code)) Code :=
  Kernel.condKernel (Γ.map (linkMap m))

instance [StandardBorelSpace A] (m : A × Code → Code) (Γ : Kernel A (Code × A)) [IsMarkovKernel Γ] :
    IsMarkovKernel (lamK m Γ) := by
  unfold lamK; infer_instance

/-- Disintegration of the link map: drawing the larger code from `lamK` given the masked pair recovers the joint
law. -/
theorem lam_disint [StandardBorelSpace A] (m : A × Code → Code) (hm : Measurable m) (Γ : Kernel A (Code × A))
    [IsMarkovKernel Γ] (J : A) (F : (A × Code) × Code → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, ∫⁻ c, F ((linkMap m z).1, c) ∂lamK m Γ (J, (linkMap m z).1) ∂Γ J = ∫⁻ z, F (linkMap m z) ∂Γ J := by
  have hl : Measurable (linkMap m) := measurable_linkMap hm
  have hg : Measurable fun b : A × Code => ∫⁻ c, F (b, c) ∂lamK m Γ (J, b) :=
    Measurable.lintegral_kernel_prod_right'' hF
  have e1 : ∫⁻ z, F (linkMap m z) ∂Γ J = ∫⁻ w, F w ∂(Γ.map (linkMap m)) J := by
    rw [Kernel.map_apply _ hl]; exact (lintegral_map hF hl).symm
  have e2 : (Γ.map (linkMap m)) J = ((Γ.map (linkMap m)).fst ⊗ₖ lamK m Γ) J := by
    unfold lamK; rw [Kernel.disintegrate]
  have e3 : ∫⁻ w, F w ∂((Γ.map (linkMap m)).fst ⊗ₖ lamK m Γ) J =
      ∫⁻ b, ∫⁻ c, F (b, c) ∂lamK m Γ (J, b) ∂(Γ.map (linkMap m)).fst J :=
    Kernel.lintegral_compProd _ _ _ hF
  have e4 : ∫⁻ b, ∫⁻ c, F (b, c) ∂lamK m Γ (J, b) ∂(Γ.map (linkMap m)).fst J =
      ∫⁻ z, ∫⁻ c, F ((linkMap m z).1, c) ∂lamK m Γ (J, (linkMap m z).1) ∂Γ J := by
    rw [Kernel.fst_apply, Kernel.map_apply _ hl, Measure.map_map measurable_fst hl]
    exact lintegral_map hg (measurable_fst.comp hl)
  rw [e1, e2, e3, e4]

/-- The step kernel of the chain: from the first state, which carries the cuts, and the current code, draw the
code of the next larger cut. -/
noncomputable def chainK (lam : ℕ → Kernel (A × (A × Code)) Code) [∀ n, IsMarkovKernel (lam n)] (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, (ℕ → A) × Code) ((ℕ → A) × Code) :=
  kmap ((lam n).comap (fun y : (Π _ : Finset.Iic n, (ℕ → A) × Code) =>
      ((y (i0 n)).1 (n + 1), ((y (i0 n)).1 n, (y (iN n)).2)))
      (((measurable_pi_apply (n + 1)).comp (measurable_fst.comp (measurable_pi_apply (i0 n)))).prodMk
        (((measurable_pi_apply n).comp (measurable_fst.comp (measurable_pi_apply (i0 n)))).prodMk
          (measurable_snd.comp (measurable_pi_apply (iN n))))))
    (fun q : (Π _ : Finset.Iic n, (ℕ → A) × Code) × Code => ((q.1 (i0 n)).1, q.2))
    ((measurable_fst.comp ((measurable_pi_apply (i0 n)).comp measurable_fst)).prodMk measurable_snd)

instance (lam : ℕ → Kernel (A × (A × Code)) Code) [∀ n, IsMarkovKernel (lam n)] (n : ℕ) :
    IsMarkovKernel (chainK lam n) := by
  unfold chainK; infer_instance

theorem lintegral_chainK (lam : ℕ → Kernel (A × (A × Code)) Code) [∀ n, IsMarkovKernel (lam n)] (n : ℕ)
    (y : Π _ : Finset.Iic n, (ℕ → A) × Code) (G : (ℕ → A) × Code → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ w, G w ∂chainK lam n y =
      ∫⁻ c, G ((y (i0 n)).1, c) ∂lam n ((y (i0 n)).1 (n + 1), ((y (i0 n)).1 n, (y (iN n)).2)) := by
  unfold chainK
  rw [lintegral_kmap _ _ _ _ _ hG]
  rfl

/-- The step formula of the chain of codes. -/
theorem lintegral_chain_step (lam : ℕ → Kernel (A × (A × Code)) Code) [∀ n, IsMarkovKernel (lam n)]
    (μ₀ : Measure (Π _ : Finset.Iic 0, (ℕ → A) × Code)) [SFinite μ₀] (n : ℕ)
    (G : ((ℕ → A) × Code) × ((ℕ → A) × Code) × ((ℕ → A) × Code) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ x, G (x 0, x n, x (n + 1)) ∂trajOf (chainK lam) μ₀ =
      ∫⁻ x, ∫⁻ c, G (x 0, x n, ((x 0).1, c)) ∂lam n ((x 0).1 (n + 1), ((x 0).1 n, (x n).2))
        ∂trajOf (chainK lam) μ₀ := by
  have hF : Measurable fun q : (Π _ : Finset.Iic n, (ℕ → A) × Code) × ((ℕ → A) × Code) =>
      G (q.1 (i0 n), q.1 (iN n), q.2) :=
    hG.comp (((measurable_pi_apply (i0 n)).comp measurable_fst).prodMk
      (((measurable_pi_apply (iN n)).comp measurable_fst).prodMk measurable_snd))
  refine (lintegral_traj_step (chainK lam) μ₀ n _ hF).trans (lintegral_congr fun x => ?_)
  exact lintegral_chainK lam n _ _ (hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

/-- The joint step of the chain: the next code is linked to the current one by the growth law. -/
theorem chain_J [StandardBorelSpace A] (m : A × Code → Code) (hm : Measurable m) (Γ : Kernel A (Code × A))
    [IsMarkovKernel Γ] (κ : Kernel A Code) [IsMarkovKernel κ] (Q : Measure (ℕ → A))
    (P : Measure (ℕ → (ℕ → A) × Code)) (n : ℕ)
    (hstepP : ∀ G : ((ℕ → A) × Code) × ((ℕ → A) × Code) × ((ℕ → A) × Code) → ℝ≥0∞, Measurable G →
      ∫⁻ x, G (x 0, x n, x (n + 1)) ∂P =
        ∫⁻ x, ∫⁻ c, G (x 0, x n, ((x 0).1, c)) ∂lamK m Γ ((x 0).1 (n + 1), ((x 0).1 n, (x n).2)) ∂P)
    (hH : ∀ g : (ℕ → A) × Code → ℝ≥0∞, Measurable g →
      ∫⁻ x, g (fun k => (x 0).1 (n + k), (x n).2) ∂P = ∫⁻ I, ∫⁻ c, g (fun k => I (n + k), c) ∂κ (I n) ∂Q)
    (hstep : ∀ φ : (ℕ → A) × (A × Code) → ℝ≥0∞, Measurable φ →
      ∫⁻ I, ∫⁻ c, φ (fun k => I (n + 1 + k), (I n, c)) ∂κ (I n) ∂Q =
        ∫⁻ I, ∫⁻ z, φ (fun k => I (n + 1 + k), (linkMap m z).1) ∂Γ (I (n + 1)) ∂Q)
    (F : (ℕ → A) × ((A × Code) × Code) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F (fun k => (x 0).1 (n + 1 + k), (((x 0).1 n, (x n).2), (x (n + 1)).2)) ∂P =
      ∫⁻ I, ∫⁻ z, F (fun k => I (n + 1 + k), linkMap m z) ∂Γ (I (n + 1)) ∂Q := by
  have hF' : Measurable fun q : ((ℕ → A) × (A × Code)) × Code => F (q.1.1, (q.1.2, q.2)) :=
    hF.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk
      measurable_snd))
  have hc : Measurable fun w : (ℕ → A) × (A × Code) => (w.1 0, w.2) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
  set ψ : (ℕ → A) × (A × Code) → ℝ≥0∞ := fun w => ∫⁻ c', F (w.1, (w.2, c')) ∂lamK m Γ (w.1 0, w.2) with hψd
  have hψ : Measurable ψ := Measurable.lintegral_kernel_prod_right' (κ := (lamK m Γ).comap _ hc) hF'
  set g : (ℕ → A) × Code → ℝ≥0∞ := fun w => ψ (fun k => w.1 (1 + k), (w.1 0, w.2)) with hgd
  have hg : Measurable g := hψ.comp ((Measurable.of_eval (f := fun w : (ℕ → A) × Code => fun k => w.1 (1 + k))
    fun k => (measurable_pi_apply (1 + k)).comp measurable_fst).prodMk
      (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd))
  have hsh : ∀ I : ℕ → A, (fun k => I (n + (1 + k))) = fun k => I (n + 1 + k) :=
    fun I => funext fun k => by rw [Nat.add_assoc]
  have e2 : ∀ (I : ℕ → A) (c : Code), g (fun k => I (n + k), c) =
      ∫⁻ c', F (fun k => I (n + 1 + k), ((I n, c), c')) ∂lamK m Γ (I (n + 1), (I n, c)) := by
    intro I c
    show ∫⁻ c', F (fun k => I (n + (1 + k)), ((I n, c), c')) ∂lamK m Γ (I (n + 1), (I n, c)) = _
    rw [hsh I]
  have hG : Measurable fun q : ((ℕ → A) × Code) × ((ℕ → A) × Code) × ((ℕ → A) × Code) =>
      F (fun k => q.1.1 (n + 1 + k), ((q.1.1 n, q.2.1.2), q.2.2.2)) :=
    hF.comp ((Measurable.of_eval
      (f := fun q : ((ℕ → A) × Code) × ((ℕ → A) × Code) × ((ℕ → A) × Code) => fun k => q.1.1 (n + 1 + k))
      fun k => (measurable_pi_apply (n + 1 + k)).comp (measurable_fst.comp measurable_fst)).prodMk
      ((((measurable_pi_apply n).comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  calc ∫⁻ x, F (fun k => (x 0).1 (n + 1 + k), (((x 0).1 n, (x n).2), (x (n + 1)).2)) ∂P
      = ∫⁻ x, ∫⁻ c', F (fun k => (x 0).1 (n + 1 + k), (((x 0).1 n, (x n).2), c'))
          ∂lamK m Γ ((x 0).1 (n + 1), ((x 0).1 n, (x n).2)) ∂P := hstepP _ hG
    _ = ∫⁻ x, g (fun k => (x 0).1 (n + k), (x n).2) ∂P :=
        lintegral_congr fun x => (e2 (x 0).1 (x n).2).symm
    _ = ∫⁻ I, ∫⁻ c, g (fun k => I (n + k), c) ∂κ (I n) ∂Q := hH g hg
    _ = ∫⁻ I, ∫⁻ c, ψ (fun k => I (n + 1 + k), (I n, c)) ∂κ (I n) ∂Q :=
        lintegral_congr fun I => lintegral_congr fun c => e2 I c
    _ = ∫⁻ I, ∫⁻ z, ψ (fun k => I (n + 1 + k), (linkMap m z).1) ∂Γ (I (n + 1)) ∂Q := hstep ψ hψ
    _ = _ := lintegral_congr fun I =>
        lam_disint m hm Γ (I (n + 1)) (fun w => F (fun k => I (n + 1 + k), w))
          (hF.comp (measurable_const.prodMk measurable_id))

/-- Equality of codes is a measurable condition. -/
theorem measurableSet_code_eq {X : Type*} [MeasurableSpace X] {f g : X → Code} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {x | f x = g x} := by
  have e : {x | f x = g x} = ⋂ j, {x | f x j = g x j} := by
    ext x; simp only [mem_ofPred_eq, mem_iInter, funext_iff]
  rw [e]
  exact MeasurableSet.iInter fun j =>
    measurableSet_eq_fun ((measurable_pi_apply j).comp hf) ((measurable_pi_apply j).comp hg)

/-- Ionescu-Tulcea's theorem for a chain of codes linked by masks: given the code laws of the cuts and the joint
laws of each code with the masked code of the next smaller cut, there is one joint law of all cuts and codes. -/
theorem chain_exists [StandardBorelSpace A] (m : A × Code → Code) (hm : Measurable m)
    (κC : ℕ → Kernel A Code) [∀ n, IsMarkovKernel (κC n)] (Γ : ℕ → Kernel A (Code × A))
    [∀ n, IsMarkovKernel (Γ n)] (Q : Measure (ℕ → A)) [SFinite Q]
    (hstep : ∀ n (φ : (ℕ → A) × (A × Code) → ℝ≥0∞), Measurable φ →
      ∫⁻ I, ∫⁻ c, φ (fun k => I (n + 1 + k), (I n, c)) ∂κC n (I n) ∂Q =
        ∫⁻ I, ∫⁻ z, φ (fun k => I (n + 1 + k), (linkMap m z).1) ∂Γ n (I (n + 1)) ∂Q)
    (hmarg : ∀ n (ψ : (ℕ → A) × Code → ℝ≥0∞), Measurable ψ →
      ∫⁻ I, ∫⁻ z, ψ (fun k => I (n + 1 + k), z.1) ∂Γ n (I (n + 1)) ∂Q =
        ∫⁻ I, ∫⁻ c, ψ (fun k => I (n + 1 + k), c) ∂κC (n + 1) (I (n + 1)) ∂Q) :
    ∃ P : Measure ((ℕ → A) × (ℕ → Code)), P.map Prod.fst = Q ∧
      (∀ n (f : A × Code → ℝ≥0∞), Measurable f →
        ∫⁻ x, f (x.1 n, x.2 n) ∂P = ∫⁻ I, ∫⁻ c, f (I n, c) ∂κC n (I n) ∂Q) ∧
      ∀ᵐ x ∂P, ∀ n, x.2 n = m (x.1 n, x.2 (n + 1)) := by
  have hconst : Measurable fun z : (ℕ → A) × Code => fun _ : Finset.Iic 0 => z :=
    Measurable.of_eval fun _ => measurable_id
  obtain ⟨κ0, hκ0⟩ : ∃ κ0 : Kernel (ℕ → A) Code, κ0 = (κC 0).comap (fun I => I 0) (measurable_pi_apply 0) :=
    ⟨_, rfl⟩
  have : IsMarkovKernel κ0 := by rw [hκ0]; infer_instance
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : Measure (Π _ : Finset.Iic 0, (ℕ → A) × Code),
      μ₀ = (Q ⊗ₘ κ0).map fun z _ => z := ⟨_, rfl⟩
  have : SFinite μ₀ := by rw [hμ₀]; infer_instance
  obtain ⟨P', hP'⟩ : ∃ P' : Measure (ℕ → (ℕ → A) × Code), P' = trajOf (chainK fun n => lamK m (Γ n)) μ₀ :=
    ⟨_, rfl⟩
  have h0 : P'.map (fun x => x 0) = Q ⊗ₘ κ0 := by
    rw [hP', map_trajOf_zero, hμ₀, Measure.map_map (measurable_pi_apply _) hconst]
    exact Measure.map_id
  have hstepP : ∀ n (G : ((ℕ → A) × Code) × ((ℕ → A) × Code) × ((ℕ → A) × Code) → ℝ≥0∞), Measurable G →
      ∫⁻ x, G (x 0, x n, x (n + 1)) ∂P' =
        ∫⁻ x, ∫⁻ c, G (x 0, x n, ((x 0).1, c)) ∂lamK m (Γ n) ((x 0).1 (n + 1), ((x 0).1 n, (x n).2)) ∂P' := by
    intro n G hG
    rw [hP']
    exact lintegral_chain_step (fun n => lamK m (Γ n)) μ₀ n G hG
  have H : ∀ n (g : (ℕ → A) × Code → ℝ≥0∞), Measurable g →
      ∫⁻ x, g (fun k => (x 0).1 (n + k), (x n).2) ∂P' = ∫⁻ I, ∫⁻ c, g (fun k => I (n + k), c) ∂κC n (I n) ∂Q := by
    intro n
    induction n with
    | zero =>
      intro g hg
      have hG : Measurable fun y : (ℕ → A) × Code => g (fun k => y.1 (0 + k), y.2) :=
        hg.comp ((Measurable.of_eval (f := fun y : (ℕ → A) × Code => fun k => y.1 (0 + k))
          fun k => (measurable_pi_apply (0 + k)).comp measurable_fst).prodMk measurable_snd)
      calc ∫⁻ x, g (fun k => (x 0).1 (0 + k), (x 0).2) ∂P'
          = ∫⁻ y, g (fun k => y.1 (0 + k), y.2) ∂P'.map (fun x => x 0) :=
            (lintegral_map hG (measurable_pi_apply 0)).symm
        _ = ∫⁻ y, g (fun k => y.1 (0 + k), y.2) ∂(Q ⊗ₘ κ0) := by rw [h0]
        _ = ∫⁻ I, ∫⁻ c, g (fun k => I (0 + k), c) ∂κ0 I ∂Q := Measure.lintegral_compProd hG
        _ = _ := by rw [hκ0]; rfl
    | succ n ih =>
      intro g hg
      exact (chain_J m hm (Γ n) (κC n) Q P' n (hstepP n) ih (hstep n) (fun u => g (u.1, u.2.2))
        (hg.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).trans (hmarg n g hg)
  have hmask : ∀ n, ∀ᵐ x ∂P', (x n).2 = m ((x 0).1 n, (x (n + 1)).2) := by
    intro n
    have hB : MeasurableSet {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)} :=
      measurableSet_code_eq (measurable_snd.comp measurable_fst)
        (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have hz : ∀ z : Code × A,
        {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)}ᶜ.indicator (1 : (A × Code) × Code → ℝ≥0∞) (linkMap m z) = 0 :=
      fun z => by
        have hmem : linkMap m z ∈ {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)} := rfl
        exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 hmem) _
    have hJ := chain_J m hm (Γ n) (κC n) Q P' n (hstepP n) (H n) (hstep n)
      (fun u => {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)}ᶜ.indicator (1 : (A × Code) × Code → ℝ≥0∞) u.2)
      ((measurable_one.indicator hB.compl).comp measurable_snd)
    have hmx : Measurable fun x : ℕ → (ℕ → A) × Code => (((x 0).1 n, (x n).2), (x (n + 1)).2) :=
      (((measurable_pi_apply n).comp (measurable_fst.comp (measurable_pi_apply 0))).prodMk
        (measurable_snd.comp (measurable_pi_apply n))).prodMk (measurable_snd.comp (measurable_pi_apply (n + 1)))
    have h1 : ∫⁻ x, {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)}ᶜ.indicator (1 : (A × Code) × Code → ℝ≥0∞)
        (((x 0).1 n, (x n).2), (x (n + 1)).2) ∂P' = 0 :=
      hJ.trans ((lintegral_congr fun I => (lintegral_congr fun z => hz z).trans lintegral_zero).trans
        lintegral_zero)
    have h2 := (lintegral_eq_zero_iff ((measurable_one.indicator hB.compl).comp hmx)).1 h1
    filter_upwards [h2] with x hx
    by_contra hne
    have hmem : (((x 0).1 n, (x n).2), (x (n + 1)).2) ∈ {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)}ᶜ := hne
    have hx' : {w : (A × Code) × Code | w.1.2 = m (w.1.1, w.2)}ᶜ.indicator (1 : (A × Code) × Code → ℝ≥0∞)
        (((x 0).1 n, (x n).2), (x (n + 1)).2) = 0 := hx
    rw [Set.indicator_of_mem hmem] at hx'
    simp at hx'
  have hΦ : Measurable fun x : ℕ → (ℕ → A) × Code => ((x 0).1, fun n => (x n).2) :=
    (measurable_fst.comp (measurable_pi_apply 0)).prodMk
      (Measurable.of_eval (f := fun x : ℕ → (ℕ → A) × Code => fun n => (x n).2)
        fun n => measurable_snd.comp (measurable_pi_apply n))
  refine ⟨P'.map fun x => ((x 0).1, fun n => (x n).2), ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hΦ]
    have e : (Prod.fst ∘ fun x : ℕ → (ℕ → A) × Code => ((x 0).1, fun n => (x n).2)) =
        Prod.fst ∘ fun x => x 0 := rfl
    rw [e, ← Measure.map_map measurable_fst (measurable_pi_apply 0), h0]
    exact Measure.fst_compProd Q κ0
  · intro n f hf
    have hf' : Measurable fun y : (ℕ → A) × (ℕ → Code) => f (y.1 n, y.2 n) :=
      hf.comp (((measurable_pi_apply n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd))
    exact (lintegral_map hf' hΦ).trans
      (H n (fun w => f (w.1 0, w.2)) (hf.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)))
  · have hS : MeasurableSet {y : (ℕ → A) × (ℕ → Code) | ∀ n, y.2 n = m (y.1 n, y.2 (n + 1))} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun n => measurableSet_code_eq ((measurable_pi_apply n).comp measurable_snd)
        (hm.comp (((measurable_pi_apply n).comp measurable_fst).prodMk
          ((measurable_pi_apply (n + 1)).comp measurable_snd)))
    rw [ae_map_iff hΦ.aemeasurable hS]
    filter_upwards [ae_all_iff.2 hmask] with x hx
    exact hx

end Link

end Piece

end IGBlueprint.Root80_4
