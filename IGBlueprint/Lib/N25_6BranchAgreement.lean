import IGBlueprint.InteriorTests
import IGBlueprint.Lib.N4_1CapImageFill
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N29_1ArgExp
import IGBlueprint.Lib.N23_1RadialCover
import InteractingSLE.Foundations.Topology.Schoenflies.Disc

set_option autoImplicit false
noncomputable section
open Set Topology Complex Metric
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- The closed outer cap is connected, so continuous arguments matched
at the real tip agree everywhere, even on a long buffered tube. -/
theorem sameBranch_eq_of_candidate {N : Nest} (hN : N.valid)
    {g : ℂ→ℂ} {α : ℝ} {a : ℂ→ℝ}
    (ha : ContinuousOn a (closure (points N.outer.inside)))
    (ha0 : a 0=α)
    (hag : ∀ z∈closure (points N.outer.inside),ArgOf (a z) (g z)) :
    EqOn (Opening.sameBranch N g α) a (closure (points N.outer.inside)) := by
  let K := closure (points N.outer.inside)
  have hspec : ContinuousOn (Opening.sameBranch N g α) K ∧
      Opening.sameBranch N g α 0=α ∧
      ∀ z∈K, ArgOf (Opening.sameBranch N g α z) (g z) :=
    Classical.epsilon_spec (p := fun b : ℂ→ℝ => ContinuousOn b K ∧ b 0=α ∧ ∀ z∈K,ArgOf (b z) (g z)) ⟨a,ha,ha0,hag⟩
  have hconn : IsPreconnected K := by
    letI : SimplyConnectedSpace (points N.outer.inside) :=
      N4_1.cap_simplyConnected hN.2.2.1
    exact (isConnected_iff_connectedSpace.2 inferInstance).isPreconnected.closure
  have h0 : (0:ℂ)∈K := by
    simpa using N4_1.cap_real_mem_closure hN.2.2.1
      (show (0:ℝ) ∈ N.outer.flat from ⟨hN.2.2.1.1.le,hN.2.2.1.2.1.le⟩)
  have hmaps : MapsTo (fun z=>Opening.sameBranch N g α z-a z) K N4_5.TT := by
    intro z hz
    have h := N4_5.sub_mem_TT (N4_5X.argOf_sub_mem_TT (hspec.2.2 z hz))
      (N4_5X.argOf_sub_mem_TT (hag z hz))
    convert h using 1 <;> ring
  intro z hz
  have he := hconn.constant_of_mapsTo N4_5.isDiscrete_TT (hspec.1.sub ha) hmaps hz h0
  dsimp at he
  rw [hspec.2.1,ha0,sub_self] at he
  exact sub_eq_zero.mp he

/-- The identity cap chart specializes the existing strict Jordan
frontier construction to the outer cap itself. -/
theorem cap_frontier_jordan {C : Cap} (hC : C.valid) :
    LQGMetric.JordanMap.IsJordanCurve (frontier (points C.inside)) := by
  have h := N4_1.cap_image_jordan hC (f:=id) continuousOn_id (injOn_id _) differentiableOn_id
    (fun _ hz=>N4_1.inside_le_hWin hC hz)
    (fun z hz=>N1_1.pt_mem_half_iff.1 (hC.2.2.1.1.2.1 hz))
    (fun x _=>by simp) (fun x _ y _ hxy=>by simpa using hxy)
  simpa only [image_id] using h

/-- For a closed Jordan disk, any continuous nonvanishing function has a
logarithm with a prescribed branch at any point of its closure. -/
theorem exists_log_jordan_closure {U : Set ℂ} (hU : IsOpen U) (hc : IsConnected U)
    (hb : Bornology.IsBounded U) (hJ : LQGMetric.JordanMap.IsJordanCurve (frontier U))
    {g : ℂ→ℂ} (hg : ContinuousOn g (closure U)) (hn : ∀ z∈closure U,g z≠0)
    {x c : ℂ} (hx : x∈closure U) (hcx : Complex.exp c=g x) :
    ∃ L : ℂ→ℂ, ContinuousOn L (closure U) ∧ L x=c ∧
      ∀ z∈closure U,Complex.exp (L z)=g z := by
  classical
  obtain ⟨p,hp⟩ := hc.nonempty
  have hpJ : p∈(frontier U)ᶜ := by
    rw [mem_compl_iff,hU.frontier_eq]
    exact fun h=>h.2 hp
  have heq : connectedComponentIn (frontier U)ᶜ p=U :=
    InteractingSLE.connectedComponentIn_compl_frontier_eq hU hc hp
  obtain ⟨e,-,-⟩ := InteractingSLE.Foundations.Schoenflies.schoenflies_closedDisc
    hJ hpJ (heq.symm ▸ hb)
  rw [heq] at e
  letI : ContractibleSpace (closedBall (0:ℂ) 1) := contractibleSpace_closedBall zero_le_one
  letI : LocallyPathConnectedSpace (closedBall (0:ℂ) 1) :=
    (convex_closedBall (0:ℂ) 1).locallyPathConnectedSpace
  letI : ContractibleSpace (closure U) := e.symm.contractibleSpace
  letI : LocallyPathConnectedSpace (closure U) := e.locallyPathConnectedSpace
  let x0 : closure U := ⟨x,hx⟩
  let f : C(closure U,ℂ) := ⟨fun z=>g z,continuousOn_iff_continuous_restrict.1 hg⟩
  obtain ⟨l,⟨hl0,hle⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    f (a₀:=x0) hcx (fun z=>hn z z.2)
  let L : ℂ→ℂ := fun z=>if hz : z∈closure U then l ⟨z,hz⟩ else 0
  have hL (z : closure U) : L z=l z := dif_pos z.2
  refine ⟨L,?_,(hL x0).trans hl0,fun z hz=>?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    exact l.continuous.congr fun z=>(hL z).symm
  · rw [hL ⟨z,hz⟩]
    exact congrFun hle ⟨z,hz⟩

/-- The normalized choice in the frozen definition has its required
continuous argument specification whenever the closed outer cap is
Jordan and the function is nonzero there. -/
theorem sameBranch_spec_of_jordan {N : Nest} (hN : N.valid)
    (hJ : LQGMetric.JordanMap.IsJordanCurve (frontier (points N.outer.inside)))
    {g : ℂ→ℂ} {α : ℝ} (hg : ContinuousOn g (closure (points N.outer.inside)))
    (hn : ∀ z∈closure (points N.outer.inside),g z≠0) (harg : ArgOf α (g 0)) :
    ContinuousOn (Opening.sameBranch N g α) (closure (points N.outer.inside)) ∧
      Opening.sameBranch N g α 0=α ∧
      ∀ z∈closure (points N.outer.inside),ArgOf (Opening.sameBranch N g α z) (g z) := by
  let U := points N.outer.inside
  have h0 : (0:ℂ)∈closure U := by
    simpa using N4_1.cap_real_mem_closure hN.2.2.1
      (show (0:ℝ) ∈ N.outer.flat from ⟨hN.2.2.1.1.le,hN.2.2.1.2.1.le⟩)
  have hconn : IsConnected U := by
    letI : SimplyConnectedSpace U := N4_1.cap_simplyConnected hN.2.2.1
    exact isConnected_iff_connectedSpace.2 inferInstance
  let c : ℂ := (Real.log ‖g 0‖ : ℂ)+(α:ℂ)*Complex.I
  have hcx : Complex.exp c=g 0 := by
    dsimp [c]
    rw [Complex.exp_add,← Complex.ofReal_exp,Real.exp_log (norm_pos_iff.2 harg.1)]
    exact harg.2.symm
  obtain ⟨L,hL,hL0,hLe⟩ := exists_log_jordan_closure N.outer.inside.isOpen hconn
    ((N4_1.isCompact_closure_cap hN.2.2.1).isBounded.subset subset_closure) hJ hg hn h0 hcx
  have ha0 : (L 0).im=α := by rw [hL0]; simp [c,Complex.mul_im]
  exact Classical.epsilon_spec (p := fun b : ℂ→ℝ => ContinuousOn b (closure U) ∧ b 0=α ∧ ∀ z∈closure U,ArgOf (b z) (g z)) ⟨fun z=>(L z).im,
    Complex.continuous_im.comp_continuousOn hL,ha0,
    fun z hz=>(hLe z hz) ▸ N29_1.argOf_exp_im (L z)⟩

end IGBlueprint.Lib.N25_6
