import IGBlueprint.Lib.N79_1RulPasCel
import IGBlueprint.Lib.N79_1RulWalFla
import IGBlueprint.Lib.N78_MuaTrp

/-!
# Node 78.1, `CoverStep`: a cell between two ordered lines as a marked region

`cell_plane`: the boundary of a cell with two ends, read in the plane. `cell_chamber`: the cell is a marked region from its first to its last contact;
the positive real axis runs along the lower line, the negative one along the upper line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N78_Myk

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N79_1RulHld (pt_emb closure_pt line_lt)
open IGBlueprint.Lib.N79_1RulPas.Two (cell_d cell_free)
open IGBlueprint.Lib.N79_1Rul (chart_strip chart_inj chart_cont chart_zero chart_image leave_mem)
open IGBlueprint.Lib.N79_1RulWal (mem_cl real_cl)

variable {F K : ℝ → ℂ} {a b c d M : ℝ}

/-- The boundary of a cell in the plane. -/
def rim (F K : ℝ → ℂ) (a b c d : ℝ) : Set ℂ := F '' Icc (lt a) (lt b) ∪ K '' Icc (lt c) (lt d)

/-- Four times inside, with the two contacts. -/
structure Ends (F K : ℝ → ℂ) (a b c d : ℝ) : Prop where
  C : Cell F K a b c d
  ha : a ∈ Ioo (0 : ℝ) 1
  hb : b ∈ Ioo (0 : ℝ) 1
  hc : c ∈ Ioo (0 : ℝ) 1
  hd : d ∈ Ioo (0 : ℝ) 1
  fst : F (lt a) = K (lt c)
  snd : F (lt b) = K (lt d)

theorem ends_of (C : Cell F K a b c d) (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) : Ends F K a b c d := by
  have h2 : c ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam C.t0I (C.opening ▸ lineArc_mem ha)
  have h3 := C.opening
  rw [lineArc_mid ha, lineArc_mid h2] at h3
  obtain ⟨hd, hd'⟩ := cell_d C hb
  exact ⟨C, ha, hb, h2, hd, pk_injective h3, hd'⟩

namespace Ends

variable (E : Ends F K a b c d)
include E

theorem ab : lt a < lt b := lt_strictMono E.ha E.hb E.C.slt
theorem cd : lt c < lt d := lt_strictMono E.hc E.hd E.C.tlt

theorem free {t : ℝ} (ht : t ∈ Ioo (lt a) (lt b)) : F t ∉ range K := cell_free E.C E.ha ht.1 fun _ => ht.2

/-- **The boundary of a cell in the plane.** -/
theorem plane (hF : ProperLine F) (hK : ProperLine K) (hB : Below F K) :
    LQGMetric.JordanMap.IsJordanCurve (rim F K a b c d) ∧ jordanIn (rim F K a b c d) = pk ⁻¹' jordanIn (loop F K a b c d) := by
  have C := E.C
  have ha := E.ha
  have hb := E.hb
  have hc := E.hc
  have hd := E.hd
  have ab := E.ab
  have cd := E.cd
  have hJ := C.jordan hF hK
  have hin : jordanIn (loop F K a b c d) ⊆ Diam := C.inside_Diam
  obtain ⟨w₀, hw₀⟩ := (InteractingSLE.WangWu.JordanSides hJ).2.2.2.1
  have hz₀ : unpk w₀ ∈ pk ⁻¹' jordanIn (loop F K a b c d) := by rw [mem_preimage, pk_unpk (hin hw₀)]; exact hw₀
  have hcomp := C.comp_eq hF hK hB hz₀
  have hdiam : loop F K a b c d ⊆ Diam := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact lineArc_mem ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
    · exact lineArc_mem ⟨hc.1.trans_le ht.1, ht.2.trans_lt hd.2⟩
  have A1 := isArcFrom_sub ab hF.cont.continuousOn hF.inj.injOn
  have A2 := isArcFrom_sub cd hK.cont.continuousOn hK.inj.injOn
  rw [← E.fst, ← E.snd] at A2
  have hΓ := isJordanCurve_arc_union A1 A2 (by
    rw [sub_image ab.le, sub_image cd.le]
    rintro w ⟨⟨t, ht, rfl⟩, ⟨u, hu, he⟩⟩
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inl (by rw [← h])
    rcases ht.2.eq_or_lt with h' | h'
    · exact Or.inr (by rw [h']; rfl)
    · exact absurd ⟨u, he⟩ (E.free ⟨h, h'⟩))
  rw [sub_image ab.le, sub_image cd.le] at hΓ
  have arcEq : ∀ {k : ℝ → ℂ} {x y : ℝ}, x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 → ∀ z, pk z ∈ lineArc k '' Icc x y ↔ z ∈ k '' Icc (lt x) (lt y) := by
    intro k x y hx hy z
    constructor
    · rintro ⟨t, ht, he⟩
      have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy.2⟩
      rw [lineArc_mid ht1] at he
      exact ⟨lt t, ⟨lt_strictMono.monotoneOn hx ht1 ht.1, lt_strictMono.monotoneOn ht1 hy ht.2⟩, pk_injective he⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨u, hu, rfl⟩ := N29_5Fin.exists_lt t
      exact ⟨u, ⟨(lt_strictMono.le_iff_le hx hu).1 ht.1, (lt_strictMono.le_iff_le hu hy).1 ht.2⟩, lineArc_mid hu⟩
  have hΓ' : ∀ z, z ∈ rim F K a b c d ↔ pk z ∈ loop F K a b c d := fun z =>
    or_congr (arcEq ha hb z).symm (arcEq hc hd z).symm
  have h0 : unpk w₀ ∈ (rim F K a b c d)ᶜ := fun h => hz₀.1 ((hΓ' _).1 h)
  have hW : connectedComponentIn (rim F K a b c d)ᶜ (unpk w₀) = pk ⁻¹' jordanIn (loop F K a b c d) := by
    refine Subset.antisymm (fun z hz => ?_) ?_
    · refine InteractingSLE.WangWu.IsPreconnected.subset_jordanIn hJ (image_preconnected isPreconnected_connectedComponentIn)
        (Set.disjoint_left.2 ?_) ⟨pk (unpk w₀), ⟨_, mem_connectedComponentIn h0, rfl⟩, hz₀⟩ ⟨z, hz, rfl⟩
      rintro _ ⟨x, hx, rfl⟩ h
      exact connectedComponentIn_subset _ _ hx ((hΓ' _).2 h)
    · exact IsPreconnected.subset_connectedComponentIn (hcomp ▸ isPreconnected_connectedComponentIn) hz₀
        fun z hz h => hz.1 ((hΓ' _).1 h)
  have hbd : IsBounded (pk ⁻¹' jordanIn (loop F K a b c d)) := by
    have hcl : IsCompact (jordanIn (loop F K a b c d) ∪ loop F K a b c d) := by
      rw [← InteractingSLE.WangWu.closure_jordanIn hJ]; exact (InteractingSLE.WangWu.isBounded_jordanIn hJ).isCompact_closure
    refine (hcl.image_of_continuousOn (continuousOn_unpk.mono (union_subset hin hdiam))).isBounded.subset fun z hz => ?_
    exact ⟨pk z, Or.inl hz, unpk_pk z⟩
  refine ⟨hΓ, ?_⟩
  rw [← hW]
  exact (connectedComponentIn_eq_jordanIn hΓ (show unpk w₀ ∈ jordanIn _ from ⟨h0, hW ▸ hbd⟩)).symm

end Ends

/-- **A cell is a marked region.** -/
theorem cell_chamber (hF : ProperLine F) (hK : ProperLine K) (hB : Below F K) (E : Ends F K a b c d) :
    ∃ D : Chamber, D.U = pt '' jordanIn (rim F K a b c d) ∧ D.marked ∧ D.enter = pt (F (lt a)) ∧ D.leave = pt (F (lt b)) ∧
      (∀ ξ : ℝ, 0 < ξ → ∃ t ∈ Ioo (lt a) (lt b), D.chart (realPt ξ) = pt (F t)) ∧
      (∀ ξ : ℝ, 0 < ξ → ∃ t ∈ Ioo (lt c) (lt d), D.chart (realPt (-ξ)) = pt (K t)) := by
  obtain ⟨hJ, hin⟩ := E.plane hF hK hB
  have ab := E.ab
  have cd := E.cd
  set Γ := rim F K a b c d with hΓ
  have ma : F (lt a) ∈ Γ := Or.inl ⟨_, ⟨le_rfl, ab.le⟩, rfl⟩
  have mb : F (lt b) ∈ Γ := Or.inl ⟨_, ⟨ab.le, le_rfl⟩, rfl⟩
  have hne : F (lt a) ≠ F (lt b) := fun h => ab.ne (hF.inj h)
  obtain ⟨z₀, hz₀⟩ := (InteractingSLE.WangWu.JordanSides hJ).2.2.2.1
  have hcc := connectedComponentIn_eq_jordanIn hJ hz₀
  obtain ⟨φ, hφ, -⟩ := N4_5.exists_stripChart hJ hz₀.1 (hcc ▸ InteractingSLE.WangWu.isBounded_jordanIn hJ) ma mb hne
  rw [hcc] at hφ
  set D : Chamber := ⟨pt '' jordanIn Γ, pt (F (lt a)), pt (F (lt b))⟩ with hD
  have hm : D.marked := ⟨φ, hφ⟩
  have hG : jordanIn Γ ⊆ Gap F K := fun z hz => by
    rw [hin] at hz; exact pk_image_iff.1 (E.C.inside_gap hF hK hB hz)
  refine ⟨D, rfl, hm, rfl, rfl, ?_⟩
  -- the chart in the plane
  have hcomp : IsCompact (closure (jordanIn Γ)) := (InteractingSLE.WangWu.isBounded_jordanIn hJ).isCompact_closure
  have hclU : closure D.U ⊆ pt '' closure (jordanIn Γ) :=
    closure_minimal (image_mono subset_closure) (hcomp.image pt_emb.continuous).isClosed
  have hcl : ∀ z ∈ closure H, pt z ∈ closure half := fun z hz => N4_5.pt_mem_closure_half (mem_cl.1 hz)
  have pc : ∀ {x : Sph}, x ∈ closure D.U → pt (value x) = x := fun {x} hx => by
    obtain ⟨w, -, rfl⟩ := hclU hx; rfl
  have him : ∀ {x : Sph}, x ∈ closure half → D.chart x ∈ closure D.U := fun {x} hx => chart_image hm ⟨x, hx, rfl⟩
  set f := localCoord D.chart with hf
  have hv : ∀ z ∈ closure H, D.chart (pt z) = pt (f z) := fun z hz => (pc (him (hcl z hz))).symm
  have hc : ContinuousOn f (closure H) := pt_emb.isInducing.continuousOn_iff.2
    (((chart_cont hm).comp pt_emb.continuous.continuousOn hcl).congr fun z hz => (hv z hz).symm)
  have hi : InjOn f (closure H) := fun z hz w hw h => pt_emb.injective
    (chart_inj hm (hcl z hz) (hcl w hw) (by rw [hv z hz, hv w hw, h]))
  have hfU : f '' H = jordanIn Γ := by
    refine pt_emb.injective.image_injective ?_
    show _ = D.U
    rw [← (chart_strip hm).1.1.1.2.2.1.image_eq]
    show pt '' (f '' H) = D.chart '' (pt '' H)
    rw [image_image, image_image]
    exact image_congr fun z hz => (hv z (subset_closure hz)).symm
  have hdf : DifferentiableOn ℂ f H := fun z hz =>
    ((chart_strip hm).1.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ (by rw [hv z (subset_closure hz)]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hlv : D.chart pole = pt (F (lt b)) := (chart_strip hm).1.2.2
  have h00 : (0 : ℂ) ∈ closure H := mem_cl.2 le_rfl
  have h0 : f 0 = F (lt a) := pt_emb.injective ((hv 0 h00).symm.trans (chart_zero hm))
  have hl : Tendsto f (cocompact ℂ ⊓ 𝓟 (closure H)) (𝓝 (F (lt b))) := by
    rw [pt_emb.isInducing.tendsto_nhds_iff, ← hlv]
    have h1 : Tendsto pt (cocompact ℂ ⊓ 𝓟 (closure H)) (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine Tendsto.mono_left ?_ inf_le_left
        rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
      · exact (eventually_principal.2 hcl).filter_mono inf_le_right
    refine ((chart_cont hm pole N1_1.pole_mem_closure_half).tendsto.comp h1).congr' ?_
    exact (eventually_principal.2 hv).filter_mono inf_le_right
  have hinf : ∀ z ∈ closure H, f z ≠ F (lt b) := fun z hz h => by
    have := chart_inj hm (hcl z hz) N1_1.pole_mem_closure_half (by rw [hv z hz, hlv, h])
    exact OnePoint.coe_ne_infty z this
  have hreal : ∀ x : ℝ, f x ∈ Γ := fun x => by
    have h1 : f x ∈ closure (jordanIn Γ) := closure_pt.1 (hv x (real_cl x) ▸ him (hcl _ (real_cl x)))
    rw [InteractingSLE.WangWu.closure_jordanIn hJ] at h1
    refine h1.resolve_left fun hx => ?_
    rw [← hfU] at hx
    obtain ⟨z, hz, e⟩ := hx
    have := hi (subset_closure hz) (real_cl x) e
    have h1 : 0 < z.im := hz
    rw [this] at h1; simp at h1
  have W : N79_1RulWal.Wall f F K (lt a) (lt b) (lt c) (lt d) := by
    refine ⟨hc, hi, hl, hF, hK, h0, h0.trans E.fst, E.snd, ab, cd, fun x => ?_, fun x h1 h2 => ?_, fun z hz => ?_⟩
    · rcases hreal x with ⟨t, -, h⟩ | ⟨t, -, h⟩
      · exact Or.inl ⟨t, h⟩
      · exact Or.inr ⟨t, h⟩
    · -- a contact of the boundary is one of the ends
      have key : ∃ t ∈ Icc (lt a) (lt b), F t = f x := by
        rcases hreal x with ⟨t, ht, h⟩ | ⟨u, hu, h⟩
        · exact ⟨t, ht, h⟩
        · obtain ⟨t, ht⟩ := h1
          have e := ht.trans h.symm
          refine ⟨t, ⟨not_lt.1 fun h3 => ?_, not_lt.1 fun h3 => ?_⟩, ht⟩
          · exact absurd hu.1 (not_le.2 (line_lt hF hK hB e E.fst h3))
          · exact absurd hu.2 (not_le.2 (line_lt hF hK hB E.snd e h3))
      obtain ⟨t, ht, h⟩ := key
      rcases ht.1.eq_or_lt with h3 | h3
      · rw [← h3, ← h0] at h
        exact_mod_cast (hi h00 (real_cl x) h).symm
      rcases ht.2.eq_or_lt with h4 | h4
      · rw [h4] at h; exact absurd h.symm (hinf _ (real_cl x))
      · exact absurd (h ▸ h2) (E.free ⟨h3, h4⟩)
    · exact (hG (hfU ▸ ⟨z, hz, rfl⟩)).1
  obtain ⟨T, τ, σ, -, L, L'⟩ := W.flanks hdf fun s hs v hv e => by
    rcases hs.lt_or_eq with h1 | h1
    · linarith [line_lt hF hK hB e E.fst h1]
    · rw [h1, E.fst] at e; linarith [hK.inj e]
  have rr : ∀ {ξ : ℝ}, 0 < ξ → ξ ∈ Side.right.ray := fun h => by simpa [Side.sign] using (N79_1RulWal.ray_mk .right h).1
  have rl : ∀ {ξ : ℝ}, 0 < ξ → -ξ ∈ Side.left.ray := fun h => by simpa [Side.sign] using (N79_1RulWal.ray_mk .left h).1
  refine ⟨fun ξ hξ => ⟨_, ⟨L.gt (rr hξ), L.lt _⟩, ?_⟩, fun ξ hξ => ⟨_, ⟨L'.gt (rl hξ), L'.lt _⟩, ?_⟩⟩
  · rw [L.eq (rr hξ)]; exact hv _ (real_cl _)
  · rw [L'.eq (rl hξ)]; exact hv _ (real_cl _)

end IGBlueprint.Lib.N78_Myk
