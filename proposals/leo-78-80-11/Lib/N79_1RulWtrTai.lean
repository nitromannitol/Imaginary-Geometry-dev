import IGBlueprint.Lib.N79_1RulWtrRom
import IGBlueprint.Lib.N79_1RulPasDsk

/-!
# Step 1b of 79.1, `TrackStep`: the last disk

`half_pre`: a connected open set, cut at a vertical line on which it is connected, has a connected left part. `last_region`: the last disk is the last region of
the gap, cut at the outer edge. `edge_conn`: the outer edge of the last disk is connected.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N79_1RulWtr

open IGBlueprint N29_1 N29_5Fin N79_1RulPas N79_1RulHld N79_1Rul

/-- **The left part of a connected open set.** -/
theorem half_pre {V : Set ℂ} {M : ℝ} (hVo : IsOpen V) (hV : IsPreconnected V) (hE : IsPreconnected (V ∩ {z | z.re = M})) :
    IsPreconnected (V ∩ {z | z.re < M}) := by
  have oL : IsOpen {z : ℂ | z.re < M} := isOpen_lt Complex.continuous_re continuous_const
  have oR : IsOpen {z : ℂ | M < z.re} := isOpen_lt continuous_const Complex.continuous_re
  -- one half of a separation is ruled out if the edge belongs to the other half
  have key : ∀ O₁ O₂ : Set ℂ, IsOpen O₁ → IsOpen O₂ → V ∩ {z | z.re < M} ⊆ O₁ ∪ O₂ → (V ∩ {z | z.re < M} ∩ O₁).Nonempty →
      (V ∩ {z | z.re < M} ∩ O₂).Nonempty → V ∩ {z | z.re = M} ⊆ interior {z | z ∈ V ∧ z.re < M → z ∈ O₁} →
      (V ∩ {z | z.re < M} ∩ (O₁ ∩ O₂)).Nonempty := by
    intro O₁ O₂ h1 h2 hsub ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩ hE'
    set G := interior {z | z ∈ V ∧ z.re < M → z ∈ O₁}
    obtain ⟨z, hz, hz1, hz2⟩ := hV ((O₁ ∩ {z | z.re < M}) ∪ {z | M < z.re} ∪ G) (O₂ ∩ {z | z.re < M})
      (((h1.inter oL).union oR).union isOpen_interior) (h2.inter oL) (fun z hz => by
        rcases lt_trichotomy z.re M with h | h | h
        · exact (hsub ⟨hz, h⟩).imp (fun h' => Or.inl (Or.inl ⟨h', h⟩)) fun h' => ⟨h', h⟩
        · exact Or.inl (Or.inr (hE' ⟨hz, h⟩))
        · exact Or.inl (Or.inl (Or.inr h))) ⟨a, ha.1, Or.inl (Or.inl ⟨ha', ha.2⟩)⟩ ⟨b, hb.1, hb', hb.2⟩
    refine ⟨z, ⟨hz, hz2.2⟩, ?_, hz2.1⟩
    rcases hz1 with (h | h) | h
    · exact h.1
    · exact absurd (show z.re < M from hz2.2) (not_lt.2 (le_of_lt h))
    · exact interior_subset h ⟨hz, hz2.2⟩
  intro O₁ O₂ h1 h2 hsub n1 n2
  -- near an edge point the left part is in one of the two sets
  have cov : V ∩ {z | z.re = M} ⊆ interior {z | z ∈ V ∧ z.re < M → z ∈ O₁} ∪ interior {z | z ∈ V ∧ z.re < M → z ∈ O₂} ∨
      (V ∩ {z | z.re < M} ∩ (O₁ ∩ O₂)).Nonempty := by
    by_cases hno : (V ∩ {z | z.re < M} ∩ (O₁ ∩ O₂)).Nonempty
    · exact Or.inr hno
    left
    rintro e ⟨he, -⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hVo e he
    have hpre : IsPreconnected (ball e ε ∩ {z | z.re < M}) := ((convex_ball e ε).inter (convex_halfSpace_re_lt M)).isPreconnected
    have hs : ball e ε ∩ {z | z.re < M} ⊆ O₁ ∪ O₂ := fun z hz => hsub ⟨hb hz.1, hz.2⟩
    have hor : ball e ε ∩ {z | z.re < M} ⊆ O₁ ∨ ball e ε ∩ {z | z.re < M} ⊆ O₂ := by
      by_contra hn
      push Not at hn
      obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb', hb''⟩⟩ := (⟨Set.not_subset.1 hn.1, Set.not_subset.1 hn.2⟩ : _ ∧ _)
      obtain ⟨z, hz, hz'⟩ := hpre O₁ O₂ h1 h2 hs ⟨b, hb', (hs hb').resolve_right hb''⟩ ⟨a, ha, (hs ha).resolve_left ha'⟩
      exact hno ⟨z, ⟨hb hz.1, hz.2⟩, hz'⟩
    exact hor.imp (fun h => mem_interior.2 ⟨ball e ε, fun z hz hz' => h ⟨hz, hz'.2⟩, isOpen_ball, mem_ball_self hε⟩)
      fun h => mem_interior.2 ⟨ball e ε, fun z hz hz' => h ⟨hz, hz'.2⟩, isOpen_ball, mem_ball_self hε⟩
  rcases cov with cov | h
  swap
  · exact h
  by_cases hA : V ∩ {z | z.re = M} ⊆ interior {z | z ∈ V ∧ z.re < M → z ∈ O₁}
  · exact key O₁ O₂ h1 h2 hsub n1 n2 hA
  by_cases hB : V ∩ {z | z.re = M} ⊆ interior {z | z ∈ V ∧ z.re < M → z ∈ O₂}
  · obtain ⟨z, hz, hz1, hz2⟩ := key O₂ O₁ h2 h1 (by rwa [union_comm]) n2 n1 hB
    exact ⟨z, hz, hz2, hz1⟩
  obtain ⟨a, ha, ha'⟩ := Set.not_subset.1 hA
  obtain ⟨b, hb, hb'⟩ := Set.not_subset.1 hB
  obtain ⟨e, he, he1, he2⟩ := hE _ _ isOpen_interior isOpen_interior cov ⟨b, hb, (cov hb).resolve_right hb'⟩ ⟨a, ha, (cov ha).resolve_left ha'⟩
  -- a point near `e` to its left
  have hN : IsOpen (V ∩ (interior {z | z ∈ V ∧ z.re < M → z ∈ O₁} ∩ interior {z | z ∈ V ∧ z.re < M → z ∈ O₂})) :=
    hVo.inter (isOpen_interior.inter isOpen_interior)
  obtain ⟨δ, hδ, -, hδ'⟩ := shift_open hN ⟨he.1, he1, he2⟩
  have hre : (e - ((δ : ℝ) : ℂ)).re < M := by
    have h3 : e.re = M := he.2
    rw [Complex.sub_re, Complex.ofReal_re, h3]; linarith
  exact ⟨_, ⟨hδ'.1, hre⟩, interior_subset hδ'.2.1 ⟨hδ'.1, hre⟩, interior_subset hδ'.2.2 ⟨hδ'.1, hre⟩⟩

variable {F K : ℝ → ℂ} {T₁ T₂ M Y Y' ρ σ : ℝ}

/-- The gap on the outer edge is the open segment between the ends of the two walls. -/
theorem edge_gap (hF : Side1 F T₁ M Y) (hK : Side1 K T₂ M Y') {z : ℂ} (hz : z.re = M) :
    (z ∈ Gap F K ↔ z.im ∈ Ioo Y Y') ∧ (z ∈ closure (Gap F K) → z.im ∈ Icc Y Y') := by
  have pF := hF.proper
  have pK := hK.proper
  have onF : ∀ (x t : ℝ), F t = (z.re : ℂ) + ((x : ℝ) : ℂ) * Complex.I → x = Y := fun x t h => by
    have h1 : (F t).re = M := by rw [h]; simp [hz]
    have h2 := hF.im_right (hF.edge h1).ge
    rw [h] at h2; simpa using h2
  have onK : ∀ (x t : ℝ), K t = (z.re : ℂ) + ((x : ℝ) : ℂ) * Complex.I → x = Y' := fun x t h => by
    have h1 : (K t).re = M := by rw [h]; simp [hz]
    have h2 := hK.im_right (hK.edge h1).ge
    rw [h] at h2; simpa using h2
  have low : z.im < Y → z ∈ downSet F := fun h => pF.mem_downSet_of_ray fun t ht ⟨u, hu⟩ => by
    have := onF (z.im - t) u (by rw [hu]; apply Complex.ext <;> simp)
    linarith
  have low' : Y < z.im → z ∈ upSet F := fun h => pF.mem_upSet_of_ray fun t ht ⟨u, hu⟩ => by
    have := onF (z.im + t) u (by rw [hu]; apply Complex.ext <;> simp)
    linarith
  have upp : Y' < z.im → z ∈ upSet K := fun h => pK.mem_upSet_of_ray fun t ht ⟨u, hu⟩ => by
    have := onK (z.im + t) u (by rw [hu]; apply Complex.ext <;> simp)
    linarith
  have upp' : z.im < Y' → z ∈ downSet K := fun h => pK.mem_downSet_of_ray fun t ht ⟨u, hu⟩ => by
    have := onK (z.im - t) u (by rw [hu]; apply Complex.ext <;> simp)
    linarith
  have c2 : z ∈ closure (Gap F K) → z.im ∈ Icc Y Y' := fun h => by
    refine ⟨not_lt.1 fun h1 => ?_, not_lt.1 fun h1 => ?_⟩
    · exact (mem_closure_upSet pF).1 (closure_mono inter_subset_left h) (low h1)
    · exact (mem_closure_downSet pK).1 (closure_mono inter_subset_right h) (upp h1)
  refine ⟨⟨fun h => ?_, fun h => ⟨low' h.1, upp' h.2⟩⟩, c2⟩
  obtain ⟨h1, h2⟩ := c2 (subset_closure h)
  refine ⟨lt_of_le_of_ne h1 fun e => (range_notMem_sides pF T₁).1 ?_, lt_of_le_of_ne h2 fun e => (range_notMem_sides pK T₂).2 ?_⟩
  · have : F T₁ = z := Complex.ext (by rw [hF.re_right le_rfl, hz]; ring) (by rw [hF.im_right le_rfl, e])
    rw [this]; exact h.1
  · have : K T₂ = z := Complex.ext (by rw [hK.re_right le_rfl, hz]; ring) (by rw [hK.im_right le_rfl, e])
    rw [this]; exact h.2

theorem seg_pre (M Y Y' : ℝ) : IsPreconnected {z : ℂ | z.re = M ∧ z.im ∈ Ioo Y Y'} := by
  have : {z : ℂ | z.re = M ∧ z.im ∈ Ioo Y Y'} = (fun y : ℝ => (M : ℂ) + (y : ℂ) * Complex.I) '' Ioo Y Y' := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨z.im, h2, by apply Complex.ext <;> simp [h1]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by simp, by simpa using hy⟩
  rw [this]; exact isPreconnected_Ioo.image _ (by fun_prop)

variable (T : Two F K M ρ σ)
include T

/-- **The last region reaches the outer edge** and is connected to its left. -/
theorem tail_edge (hF : Side1 F T₁ M Y) (hK : Side1 K T₂ M Y') {V : Set ℂ} (hV : Tail F K σ V) {z₀ : ℂ} (h0 : z₀ ∈ V) (h0' : z₀.re < M) :
    IsOpen V ∧ IsPreconnected V ∧ V ⊆ Gap F K ∧ {z : ℂ | z.re = M ∧ z.im ∈ Ioo Y Y'} ⊆ V ∧ IsPreconnected (V ∩ {z | z.re < M}) := by
  have pF := T.pF
  have pK := T.pK
  obtain ⟨a, c, C, ha, -, rfl⟩ := hV
  have hJ := C.jordan pF pK
  have hcomp := C.comp_eq pF pK T.below h0
  set V := pk ⁻¹' jordanIn (loop F K a 1 c 1) with hVd
  have hVo : IsOpen V := (InteractingSLE.WangWu.isOpen_jordanIn hJ).preimage continuous_pk
  have hVp : IsPreconnected V := by rw [← hcomp]; exact isPreconnected_connectedComponentIn
  have hVG : V ⊆ Gap F K := by rw [← hcomp]; exact connectedComponentIn_subset _ _
  have hz₀G := hVG h0
  have hsub : V ∩ {z | z.re = M} ⊆ {z : ℂ | z.re = M ∧ z.im ∈ Ioo Y Y'} := fun z hz => ⟨hz.2, (edge_gap hF hK hz.2).1.1 (hVG hz.1)⟩
  have hne : (V ∩ {z | z.re = M}).Nonempty := by
    by_contra hno
    have hleft : V ⊆ {z | z.re < M} := by
      intro z hz
      by_contra h
      have h1 : z₀.re ∈ Complex.re '' V := ⟨z₀, h0, rfl⟩
      have h2 : z.re ∈ Complex.re '' V := ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hw'⟩ := (hVp.image Complex.re Complex.continuous_re.continuousOn).ordConnected.out h1 h2 ⟨h0'.le, not_lt.1 h⟩
      exact hno ⟨w, hw, hw'⟩
    have hbd : IsBounded V := gap_bounded pF pK (M := M) hVG fun z hz => ⟨(T.gap z (hVG hz)).le, (hleft hz).le⟩
    have h1 : (1 : ℂ) ∈ closure (jordanIn (loop F K a 1 c 1)) := by
      rw [InteractingSLE.WangWu.closure_jordanIn hJ]
      exact Or.inr (Or.inl ⟨1, ⟨C.slt.le, le_rfl⟩, lineArc_one⟩)
    have h2 : jordanIn (loop F K a 1 c 1) ⊆ pk '' closure V := fun w hw =>
      ⟨unpk w, subset_closure (by rw [hVd, mem_preimage, pk_unpk (C.inside_Diam hw)]; exact hw), pk_unpk (C.inside_Diam hw)⟩
    obtain ⟨w, -, hw⟩ := closure_minimal h2 (hbd.isCompact_closure.image continuous_pk).isClosed h1
    exact one_notMem_Diam (hw ▸ pk_mem w)
  have hE : {z : ℂ | z.re = M ∧ z.im ∈ Ioo Y Y'} ⊆ V := by
    obtain ⟨e, he, he'⟩ := hne
    rw [← hcomp] at he ⊢
    rw [connectedComponentIn_eq he]
    exact (seg_pre M Y Y').subset_connectedComponentIn (hsub ⟨hcomp ▸ he, he'⟩) fun z hz => (edge_gap hF hK hz.1).1.2 hz.2
  refine ⟨hVo, hVp, hVG, hE, half_pre hVo hVp ?_⟩
  rw [Subset.antisymm hsub fun z hz => ⟨hE hz, hz.1⟩]
  exact seg_pre M Y Y'

omit T

variable {I : AnnularCut} {A : Curve} {second : Bool} {f g : ℝ → ℂ} {e e' s₀ s₀' H : ℝ}

/-- **The last disk is the last region, cut at the outer edge.** -/
theorem last_region (S : N79_1RulPas.Stage I A second f g e e' s₀ s₀' H Y Y' ρ σ) {D : Chamber} (hD : IsLast I A second D) :
    ∃ V, Tail (dev f s₀ H) (dev g s₀' H) σ V ∧ IsOpen V ∧ {z : ℂ | z.re = I.modulus ∧ z.im ∈ Ioo Y Y'} ⊆ V ∧
      D.U = pt '' (V ∩ {z | z.re < I.modulus}) ∧ V ⊆ Gap (dev f s₀ H) (dev g s₀' H) := by
  have X := S.frame.X
  have T := S.two
  have hF := side_dev X.D X.wide X.s1 X.re X.right
  have hK := side_dev X.D' X.wide X.s1' X.re' X.right'
  have hD1 := hD.1
  rw [S.disks] at hD1
  obtain ⟨hc, hm, hG, -⟩ := hD1
  obtain ⟨U, hUD, z, hz, hUz⟩ := S.frame.read hc
  have hGU : U ⊆ Gap f g := fun z hz => by
    obtain ⟨w, hw, he⟩ := hG (hUD ▸ ⟨z, hz, rfl⟩ : pt z ∈ D.U)
    rwa [← pt_emb.injective he]
  have hmax : ∀ V : Set ℂ, IsPreconnected V → V ⊆ Duo.room f g s₀ s₀' H I.modulus → (V ∩ U).Nonempty → V ⊆ U := by
    rintro V hV hVR ⟨w, hw1, hw2⟩
    rw [hUz] at hw2 ⊢
    rw [connectedComponentIn_eq hw2]
    exact hV.subset_connectedComponentIn hw1 hVR
  have hUR : U ⊆ Duo.room f g s₀ s₀' H I.modulus := by rw [hUz]; exact connectedComponentIn_subset _ _
  have hUp : IsPreconnected U := by rw [hUz]; exact isPreconnected_connectedComponentIn
  have hUG := X.comp_gap hUR hGU hmax
  have hzU : z ∈ U := by rw [hUz]; exact mem_connectedComponentIn hz
  have hUW := hUp.subset_connectedComponentIn hzU hUG
  obtain ⟨x, c, hxc, -, -, h⟩ := zone T (hUG hzU)
  rcases h with ⟨x', c', -, -, -, -, -, hr⟩ | ⟨free, hr⟩
  · exfalso
    obtain ⟨w, hw, hw'⟩ := hD.2
    have hw : w.re = I.modulus := hw
    have h1 : w ∈ closure (connectedComponentIn (Gap (dev f s₀ H) (dev g s₀' H)) z) :=
      closure_mono hUW (closure_pt.1 (by rw [hw', ← hUD]; exact (Nea.ends_closure hm).2))
    have h2 : w.re ≤ ρ := closure_minimal (T.room_facts hr).left (isClosed_le Complex.continuous_re continuous_const) h1
    linarith [T.ρM]
  have e1 : x = σ := le_antisymm (T.last x ⟨c, hxc.symm⟩) (not_lt.1 fun h => free σ h T.meet)
  subst e1
  have hzM : z.re < I.modulus := (hUR hzU).1.2
  obtain ⟨g1, -, g3, g4, g5⟩ := tail_edge T hF hK hr (hUW hzU) hzM
  refine ⟨_, hr, g1, g4, ?_, g3⟩
  rw [hUD]
  congr 1
  refine Subset.antisymm (fun w hw => ⟨hUW hw, (hUR hw).1.2⟩) (hmax _ g5 (fun w hw => ⟨⟨T.gap w (g3 hw.1), hw.2⟩, ?_, ?_⟩) ⟨z, ⟨hUW hzU, hzM⟩, hzU⟩)
  · rintro ⟨t, rfl⟩; exact (range_notMem_sides T.pF t).1 (g3 hw.1).1
  · rintro ⟨t, rfl⟩; exact (range_notMem_sides T.pK t).2 (g3 hw.1).2

/-- **The outer edge of the last disk is connected.** -/
theorem edge_conn (S : N79_1RulPas.Stage I A second f g e e' s₀ s₀' H Y Y' ρ σ) {D : Chamber} (hD : IsLast I A second D) :
    IsPreconnected (closure D.U ∩ I.oneEdge) := by
  have X := S.frame.X
  have hF := side_dev X.D X.wide X.s1 X.re X.right
  have hK := side_dev X.D' X.wide X.s1' X.re' X.right'
  obtain ⟨V, -, hVo, hE, hU, hVG⟩ := last_region S hD
  refine ((seg_pre I.modulus Y Y').image pt OnePoint.continuous_coe.continuousOn).subset_closure ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨?_, ⟨z, hz.1, rfl⟩⟩
    rw [hU]
    refine closure_pt.2 (mem_closure_iff.2 fun O hO hzO => ?_)
    obtain ⟨δ, hδ, -, h⟩ := shift_open (hVo.inter hO) ⟨hE hz, hzO⟩
    exact ⟨_, h.2, h.1, by
      show (z - ((δ : ℝ) : ℂ)).re < I.modulus
      have h3 : z.re = I.modulus := hz.1
      rw [Complex.sub_re, Complex.ofReal_re, h3]; linarith⟩
  · rintro _ ⟨h, z, hz, rfl⟩
    have hz : z.re = I.modulus := hz
    rw [hU] at h
    have h1 := (edge_gap hF hK hz).2 (closure_mono (inter_subset_left.trans hVG) (closure_pt.1 h))
    refine closure_pt.2 ?_
    have h2 : z = (I.modulus : ℂ) + (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hz]
    have h3 : z.im ∈ closure (Ioo Y Y') := by rw [closure_Ioo X.ends.ne]; exact h1
    have h4 : Continuous fun y : ℝ => (I.modulus : ℂ) + (y : ℂ) * Complex.I := by fun_prop
    rw [h2]
    exact closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact ⟨by simp, by simpa using hy⟩) (image_closure_subset_closure_image h4 ⟨_, h3, rfl⟩)

end IGBlueprint.Lib.N79_1RulWtr
