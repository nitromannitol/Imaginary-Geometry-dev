import IGBlueprint.Lib.N78_MhdLoc
import IGBlueprint.Lib.N79_1RulWtrTai
import IGBlueprint.Lib.N79_1RulWalTop

/-!
# Node 78.1, the graph of the flow law: the chambers of a held line which has an ordered partner

`far_pole`: no chamber reaches the point at infinity. `base_in`: a chamber which starts at the driver has both nearest base points on its boundary.
`same_marks`: a complete chamber is determined by its region. `in_listed`: each point of the gap off the two banks lies in a complete chamber or in the
last one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mhg

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N79_1RulHld
open IGBlueprint.Lib.N79_1Rul (complete IsLast)
open IGBlueprint.Lib.N79_1RulPas (Stage Two Room)
open IGBlueprint.Lib.N78_Mhd (exists_seat last_of)

variable {I : AnnularCut} {A B : Curve} {second : Bool} {D D' D₀ : Chamber}

theorem exists_set (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) :
    ∃ l l' φ φ' e e' s₀ s₀' H Y Y', N79_1RulWal.Set2 I A second l l' φ φ' e e' s₀ s₀' H Y Y' := by
  obtain ⟨hs, hT, ⟨y, P⟩, -⟩ := exists_seat hI o
  cases second
  · obtain ⟨φ, φ', s₀, s₀', X⟩ := N79_1RulWal.set_second hs P hT
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, X⟩
  · obtain ⟨φ, φ', X⟩ := N79_1RulWal.set_first hs P hT
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, X⟩

/-- No chamber reaches the point at infinity. -/
theorem far_pole (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ I.disks A second) : pole ∉ closure D.U := by
  obtain ⟨l, l', φ, φ', e, e', s₀, s₀', H, Y, Y', X⟩ := exists_set hI o
  exact (N79_1RulWal.halves X hD).choose_spec.1.far

/-- **The base points of the first chamber.** -/
theorem base_in (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hs : second = false) (hD : D ∈ I.disks A second)
    (he : D.enter = I.start false) (σ : Side) : ∃ x : ℝ, D.chart (realPt x) = pt ((I.nearestBase A σ : ℂ) * Complex.I) := by
  obtain ⟨l, l', φ, φ', e, e', s₀, s₀', H, Y, Y', X⟩ := exists_set hI o
  obtain ⟨T, P, -, h⟩ := N79_1RulWal.halves X hD
  obtain ⟨m, G, ψ, ρ, c, r₀, T₁, y, h', a, a', S⟩ := h σ
  obtain ⟨-, ha⟩ := S.first_iff.1 ⟨hs, he⟩
  have h2 : 1 < a' := by
    rcases S.first hs with h | h
    · exact h.2
    · linarith
  obtain ⟨x, hx, hx1⟩ := S.L.surj (t := 1) ⟨by rw [ha]; exact one_pos, h2⟩
  refine ⟨x, ?_⟩
  show D.chart (pt (x : ℂ)) = _
  rw [P.val _ (N79_1RulWal.real_cl x), ← S.L.eq hx, hx1, S.B.mid zero_le_one le_rfl, S.near hs]; congr 2; push_cast; ring

/-- **A complete chamber is determined by its region.** -/
theorem same_marks (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD : D ∈ complete I A second)
    (hD' : D' ∈ complete I A second) (h : D.U = D'.U) : D = D' := by
  obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := exists_seat hI o
  have S := S.stage
  obtain ⟨s, s', W, hR, hU, h1, h2⟩ := S.complete_spec hD
  obtain ⟨t, t', W', hR', hU', h1', h2'⟩ := S.complete_spec hD'
  have hW : W = W' := pt_emb.injective.image_injective (hU.symm.trans (h.trans hU'))
  subst hW
  have R := S.two.room_facts hR
  have R' := S.two.room_facts hR'
  have hcl := N79_1Rul.Nea.ends_closure hD.1.2.1
  have c1 : N79_1RulHld.dev f s₀ H s ∈ closure W := closure_pt.1 (by rw [← h1, ← hU]; exact hcl.1)
  have c2 : N79_1RulHld.dev f s₀ H s' ∈ closure W := closure_pt.1 (by rw [← h2, ← hU]; exact hcl.2)
  have r := R.lt
  have r' := R'.lt
  have k : s = t ∧ s' = t' := by
    rcases R'.contact s c1 R.fst with a | a <;> rcases R'.contact s' c2 R.snd with b | b
    · linarith
    · exact ⟨a, b⟩
    · linarith
    · linarith
  cases D; cases D'
  simp only at h h1 h2 h1' h2'
  rw [h, h1, h2, h1', h2', k.1, k.2]

/-- A path off the banks in the open strip which leaves the gap. -/
def Esc (I : AnnularCut) (A : Curve) (second : Bool) (z : ℂ) : Prop :=
  ∃ γ : C(unitInterval, ℂ), γ 0 = z ∧ γ 1 ∉ I.gap A second ∧ ∀ t, pt (γ t) ∈ I.strip \ ((I.pieces A second).1.trace ∪ (I.pieces A second).2.trace)

/-- A chamber contains no point with such a path. -/
theorem esc_off (hD : D ∈ I.disks A second) {z : ℂ} (h : Esc I A second z) : pt z ∉ D.U := by
  obtain ⟨γ, h0, h1, h2⟩ := h
  intro hz
  obtain ⟨⟨w, hw, hU⟩, -, hG, -⟩ := hD
  have hc : IsPreconnected (range fun t => pt (γ t)) := isPreconnected_range (OnePoint.continuous_coe.comp γ.continuous)
  have hz' : D.U = connectedComponentIn (I.strip \ ((I.pieces A second).1.trace ∪ (I.pieces A second).2.trace)) (pt z) := by
    rw [hU] at hz ⊢; exact connectedComponentIn_eq hz
  have h3 : pt (γ 1) ∈ D.U := by
    rw [hz']
    exact hc.subset_connectedComponentIn ⟨0, by simp only [h0]⟩ (by rintro _ ⟨t, rfl⟩; exact h2 t) ⟨1, rfl⟩
  obtain ⟨v, hv, he⟩ := hG h3
  exact h1 (pt_emb.injective he ▸ hv)

/-- **Each point off the banks is in a chamber or can leave the gap.** -/
theorem in_listed (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hD₀ : IsLast I A second D₀) {z : ℂ}
    (hz : z.re ∈ Ioo 0 I.modulus) (hB : pt z ∉ (I.pieces A second).1.trace ∪ (I.pieces A second).2.trace) :
    pt z ∈ D₀.U ∨ (∃ D ∈ complete I A second, pt z ∈ D.U) ∨ Esc I A second z := by
  obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := exists_seat hI o
  have S := S.stage
  have X := S.frame.X
  have T := S.two
  have hzR : z ∈ Duo.room f g s₀ s₀' H I.modulus := by
    have h1 : pt z ∈ I.strip \ ((I.pieces A second).1.trace ∪ (I.pieces A second).2.trace) := ⟨⟨z, hz, rfl⟩, hB⟩
    rw [S.frame.strip_eq] at h1
    obtain ⟨w, hw, h2⟩ := h1
    rwa [← pt_emb.injective h2]
  have hRo : IsOpen (Duo.room f g s₀ s₀' H I.modulus) := by
    have h1 : IsOpen {z : ℂ | z.re ∈ Ioo 0 I.modulus} := isOpen_Ioo.preimage Complex.continuous_re
    exact h1.inter ((N79_1RulPas.closed_line T.pF).isOpen_compl.inter (N79_1RulPas.closed_line T.pK).isOpen_compl)
  set U := connectedComponentIn (Duo.room f g s₀ s₀' H I.modulus) z with hU
  have hUR : U ⊆ Duo.room f g s₀ s₀' H I.modulus := connectedComponentIn_subset _ _
  have hzU : z ∈ U := mem_connectedComponentIn hzR
  have hUp : IsPreconnected U := isPreconnected_connectedComponentIn
  by_cases hG : U ⊆ Gap f g
  swap
  · obtain ⟨z', hz', hn⟩ := not_subset.1 hG
    right; right
    have hpc : IsPathConnected U := (hRo.connectedComponentIn.isConnected_iff_isPathConnected).1 ⟨⟨z, hzU⟩, hUp⟩
    obtain ⟨γ, hγ⟩ := hpc.joinedIn z hzU z' hz'
    refine ⟨γ.toContinuousMap, γ.source, ?_, fun t => ?_⟩
    · show γ 1 ∉ _; rw [γ.target, S.gap]; exact hn
    · rw [S.frame.strip_eq]; exact ⟨_, hUR (hγ t), rfl⟩
  have hmax : ∀ V : Set ℂ, IsPreconnected V → V ⊆ Duo.room f g s₀ s₀' H I.modulus → (V ∩ U).Nonempty → V ⊆ U := by
    rintro V hV hVR ⟨w, hw1, hw2⟩
    rw [hU] at hw2 ⊢
    rw [connectedComponentIn_eq hw2]
    exact hV.subset_connectedComponentIn hw1 hVR
  have hUG := X.comp_gap hUR hG hmax
  have hzG := hUG hzU
  obtain ⟨x, c, hxc, -, -, h⟩ := N79_1RulWtr.zone T hzG
  rcases h with ⟨x', c', -, -, -, -, -, hr⟩ | ⟨free, hr⟩
  · right; left
    have R := T.room_facts hr
    obtain ⟨D, hD, h1, h2⟩ := S.complete_exists R.pos R.lt R.fst R.snd R.free
    obtain ⟨t, t', W, hR, hDU, h3, h4⟩ := S.complete_spec hD
    obtain rfl := T.pF.inj (pt_emb.injective (h1.symm.trans h3))
    obtain rfl := T.pF.inj (pt_emb.injective (h2.symm.trans h4))
    refine ⟨D, hD, ?_⟩
    rw [hDU, N79_1RulPas.Two.room_eq T.pK hR hr]
    exact ⟨z, mem_connectedComponentIn hzG, rfl⟩
  · left
    have e1 : x = σ := le_antisymm (T.last x ⟨c, hxc.symm⟩) (not_lt.1 fun h => free σ h T.meet)
    subst e1
    obtain ⟨V, hV, -, -, hDU, -⟩ := N79_1RulWtr.last_region S hD₀
    rw [hDU, N79_1RulWtr.tail_eq T.pK hV hr]
    exact ⟨z, ⟨mem_connectedComponentIn hzG, hz.2⟩, rfl⟩

end IGBlueprint.Lib.N78_Mhg
