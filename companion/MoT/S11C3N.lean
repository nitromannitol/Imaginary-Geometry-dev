import MoT.S13R1G
import MoT.S11C3K

/-!
# 11.C3, part N: every pair of pieces, for one good pair (field, curve)

`any_piece`: an arbitrary piece is the chosen one up to a dilation of the chart (13.C0). `cut_of`: the rules of 11.6 for all pairs of pieces, from the
seam in the normalized charts. `unit_pieces`: the pieces of `(h, c)` and those of `(h, c)` in the unit chart of `h`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsSimpleChord)
open IGBlueprint.Lib
open IGBlueprint.Lib.CurveBorel
open scoped Classical NNReal ENNReal

namespace MoT.S11C3

open Anc Sk11 S11ZA2 S13C2

attribute [local instance] sphMetric sph_secondCountable polish_sph borel_sph

variable {γ w : ℝ} {𝒢 : Set Curve} (K : Pick γ 𝒢)

/-- **An arbitrary piece is the chosen one, up to a dilation.** -/
theorem any_piece (h𝒢 : GoodSet γ w 𝒢) {g : HField} {c : Curve} (hc : c ∈ 𝒢) (s : Side) (hn : 0 < nrmI γ g s) {p : Piece} (hp : IsPiece half (wl s c) p) :
    ∃ β : ℝ, 0 < β ∧ pieceField γ g p = chg γ hWin (mulChart (β : ℂ)) (K.XI s (g, c)) ∧ ∀ v : ℝ, 0 < v → p.u s.opp v = K.clk s (nrmI γ g s) c (β * v) := by
  obtain ⟨η, hη, hpar⟩ := h𝒢.par c hc
  obtain ⟨p₀, h1, h2, h3⟩ := K.piece hc s
  obtain ⟨α, hα, e1, -, e2, -⟩ := S13C0.determined (h𝒢.walls c hc s) hp h1 ((whole hη hpar hp).dom.trans (whole hη hpar h1).dom.symm)
    S13C1.pole_notMem_half
  have hl := K.lam_pos s c (nrmI γ g s)
  have hβ : 0 < α / K.lam s c (nrmI γ g s) := div_pos hα hl
  refine ⟨α / K.lam s c (nrmI γ g s), hβ, ?_, fun v hv => ?_⟩
  · show chg γ hWin (localCoord p.F) g = chg γ hWin _ (K.X s (nrmI γ g s) (g, c))
    rw [K.X_eq hc, chg_comp γ (K.conf hc hη hpar s hn) (conf_mul_half hβ)]
    refine S03S2.chg_congr' γ (fun z hz => ?_) g
    show value (p.F (pt z)) = value (K.F s c (pt ((K.lam s c (nrmI γ g s) : ℂ) * (((α / K.lam s c (nrmI γ g s) : ℝ) : ℂ) * z))))
    rw [e1 z hz, h2, ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hl.ne']
  · rw [e2 s.opp v hv, h3]
    show _ = K.tim s c (K.lam s c (nrmI γ g s) * (α / K.lam s c (nrmI γ g s) * v))
    rw [← mul_assoc, mul_div_cancel₀ _ hl.ne']

theorem bead_dil (h : HField) {q : ℝ} (hq : 0 < q) : Bead.of γ (chg γ hWin (mulChart (q : ℂ)) h) = Bead.of γ h :=
  ((DBead.mk_eq_iff γ (h, Fin.elim0) (chg γ hWin (mulChart (q : ℂ)) h, Fin.elim0)).2 ⟨q, hq, Prod.ext rfl (funext fun i => i.elim0)⟩).symm

/-- The length of a good field has no atoms and full support. -/
theorem good_diffuse {h : HField} (Hg : S11ZA2.Good γ h) (s : Side) : diffuseSupport (Ioi 0) (bankLen γ h s) := by
  have G := Hg.grow s
  have hd : ∀ {a b : ℝ}, a ≤ b → bankLen γ h s (Ioc 0 b) ≤ bankLen γ h s (Ioc 0 a) + bankLen γ h s (Ioc a b) := fun {a b} hab =>
    (measure_mono fun x hx => (le_or_gt x a).imp (fun h' => ⟨hx.1, h'⟩) fun h' => ⟨h', hx.2⟩).trans (measure_union_le _ _)
  constructor
  · intro x
    rcases le_or_gt x 0 with hx | hx
    · refine measure_mono_null (t := (Ioi 0)ᶜ) (singleton_subset_iff.2 (not_lt.2 hx)) ?_
      unfold bankLen; rw [Measure.restrict_apply measurableSet_Ioi.compl, compl_inter_self, measure_empty]
    · have h1 : Tendsto (fun v => len γ s h v + bankLen γ h s {x}) (𝓝[<] x) (𝓝 (len γ s h x + bankLen γ h s {x})) :=
        (((G.cont.continuousAt (Ioi_mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds)).add tendsto_const_nhds
      have h2 : len γ s h x + bankLen γ h s {x} ≤ len γ s h x := by
        refine le_of_tendsto h1 ?_
        filter_upwards [self_mem_nhdsWithin] with v (hvx : v < x)
        rw [← bankLen_Ioc, ← bankLen_Ioc, ← measure_union (disjoint_singleton_right.2 fun h' => not_lt.2 h'.2 hvx) (measurableSet_singleton x)]
        exact measure_mono (union_subset (Ioc_subset_Ioc_right hvx.le) (singleton_subset_iff.2 ⟨hx, le_rfl⟩))
      exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left (G.fin x).ne).1 (h2.trans_eq (add_zero _).symm))
  · intro B hB hBo ⟨x, hx⟩
    have hx0 : 0 < x := hB hx
    obtain ⟨u, hu, hs⟩ := exists_Ioc_subset_of_mem_nhds (hBo.mem_nhds hx) ⟨x - 1, by linarith⟩
    obtain ⟨v, hv, hvx⟩ := exists_between (max_lt hu hx0)
    have hv0 : 0 < v := (le_max_right _ _).trans_lt hv
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 fun h0 => ?_) (measure_mono (show Ioc v x ⊆ B from fun z hz =>
      hs ⟨((le_max_left _ _).trans_lt hv).trans hz.1, hz.2⟩))
    have h1 := hd hvx.le
    rw [h0, add_zero, bankLen_Ioc, bankLen_Ioc] at h1
    exact not_lt.2 h1 (G.mono hv0 hx0 hvx)

/-- What is proved for a pair (field, curve). -/
structure CutOf (γ : ℝ) (b : Bead γ × Bead γ) (g : HField) (c : Curve) : Prop where
  bead : ∀ q, PiecesOf c q → b = (Bead.of γ (pieceField γ g (q .left)), Bead.of γ (pieceField γ g (q .right)))
  rules : ∀ q, PiecesOf c q → PieceMatch γ g q

theorem cut_of (hγ : γ ∈ Ioo 0 2) (h𝒢 : GoodSet γ w 𝒢) {g : HField} {c : Curve} (hc : c ∈ 𝒢) (hn : ∀ s, 0 < nrmI γ g s)
    (HL : S11ZA2.Good γ (K.XI .left (g, c))) (HR : S11ZA2.Good γ (K.XI .right (g, c)))
    (hs : ∀ x x' : ℝ, 0 < x → 0 < x' → (K.clk .left (nrmI γ g .left) c x = K.clk .right (nrmI γ g .right) c x' ↔
        len γ .right (K.XI .left (g, c)) x = len γ .left (K.XI .right (g, c)) x')) :
    CutOf γ (Bead.of γ (K.XI .left (g, c)), Bead.of γ (K.XI .right (g, c))) g c := by
  constructor
  · intro q hq
    obtain ⟨β, hβ, e, -⟩ := any_piece K h𝒢 hc .left (hn _) (hq .left)
    obtain ⟨β', hβ', e', -⟩ := any_piece K h𝒢 hc .right (hn _) (hq .right)
    rw [e, e', bead_dil _ hβ, bead_dil _ hβ']
  · intro q hq
    obtain ⟨β, hβ, e, hu⟩ := any_piece K h𝒢 hc .left (hn _) (hq .left)
    obtain ⟨β', hβ', e', hu'⟩ := any_piece K h𝒢 hc .right (hn _) (hq .right)
    have G := HL.dil hγ hβ
    have G' := HR.dil hγ hβ'
    refine ⟨fun x hx x' hx' => ?_, fun x => ?_, fun x => ?_, ?_, ?_⟩
    · have h1 : (q .left).u .right x = _ := hu x hx
      have h2 : (q .right).u .left x' = _ := hu' x' hx'
      rw [h1, h2, e, e', bankLen_Ioc, bankLen_Ioc, (good_dil hγ HL.edge hβ).2, (good_dil hγ HR.edge hβ').2]
      exact hs _ _ (mul_pos hβ hx) (mul_pos hβ' hx')
    · rw [e, bankLen_Ioc]; exact (G.grow .right).fin x
    · rw [e', bankLen_Ioc]; exact (G'.grow .left).fin x
    · rw [e]; exact good_diffuse G .right
    · rw [e']; exact good_diffuse G' .left

/-- The rules in the chart `z ↦ a z` of the field and of the curve. -/
theorem CutOf.undo {b : Bead γ × Bead γ} {a : ℝ} (ha : 0 < a) {h : HField} {c : Curve}
    (H1 : CutOf γ b (chg γ hWin (mulChart (a : ℂ)) h) (c.map (S16RB.mul (a : ℂ)⁻¹))) : CutOf γ b h c := by
  have key : ∀ q, PiecesOf c q → ∃ q', PiecesOf (c.map (S16RB.mul (a : ℂ)⁻¹)) q' ∧
      (∀ s, pieceField γ (chg γ hWin (mulChart (a : ℂ)) h) (q' s) = pieceField γ h (q s)) ∧
      ∀ x x', ((q' .left).u .right x = (q' .right).u .left x' ↔ (q .left).u .right x = (q .right).u .left x') := by
    intro q hq
    have hw : ∀ s t, walls (sideOf s) (fun _ : Fin 1 => c.map (S16RB.mul (a : ℂ)⁻¹)) t = (walls (sideOf s) (fun _ : Fin 1 => c) t).map (S16RB.mul (a : ℂ)⁻¹) :=
      fun s t => S13R1.walls_map ha (sideOf s) (fun _ => c) t
    refine ⟨fun s => S13R1.movePc a (walls (sideOf s) fun _ => c) (q s), fun s => S13R1.isPiece_move ha (hw s) (hq s), fun s => ?_, fun x x' => ?_⟩
    · have hp := hq s
      have h5 : S16RB.mul (a : ℂ)⁻¹ '' (q s).U ⊆ onSphere hWin := by
        have h6 : (q s).U ⊆ half := by
          obtain ⟨z, -, e⟩ := hp.1
          rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
        exact (image_mono h6).trans (S13R1.half_inv ha).subset
      exact S16RB.chg_mul γ (Complex.ofReal_ne_zero.2 ha.ne') (conf_mul_half ha) (hp.2 .left).1.1 h5 h
    · have e1 : walls (sideOf .left) (fun _ : Fin 1 => c) .right = c := wall_opp .left c
      have e2 : walls (sideOf .right) (fun _ : Fin 1 => c) .left = c := wall_opp .right c
      show S13R1.tm a (walls (sideOf .left) (fun _ : Fin 1 => c) .right) _ = S13R1.tm a (walls (sideOf .right) (fun _ : Fin 1 => c) .left) _ ↔ _
      rw [e1, e2]
      exact (S13R1.tm a c).injective.eq_iff
  constructor
  · intro q hq
    obtain ⟨q', h1, h2, -⟩ := key q hq
    rw [H1.bead q' h1, h2, h2]
  · intro q hq
    obtain ⟨q', h1, h2, h3⟩ := key q hq
    have h4 := H1.rules q' h1
    refine ⟨fun x hx x' hx' => ?_, ?_, ?_, ?_, ?_⟩
    · rw [← h3, ← h2, ← h2]; exact h4.seam x hx x' hx'
    · rw [← h2]; exact h4.finL
    · rw [← h2]; exact h4.finR
    · rw [← h2]; exact h4.diffuseL
    · rw [← h2]; exact h4.diffuseR

end MoT.S11C3
