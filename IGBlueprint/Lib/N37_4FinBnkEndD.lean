import IGBlueprint.Lib.N37_4FinBnkEndB
import IGBlueprint.Lib.N37_4FinBnkEndC

/-!
# Node 37.4, `EndStep`: the opening curve is an initial part of the response

`end_live`: the second line up to the end of the opening curve is the second ray. `end_visit`: this end is a time of the visit of the face.
`end_entry`: the opening. `endStep`: the step.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Prop
  IGBlueprint.Lib.N25_6Fin
open QuantumZipper (H)

variable {U V : Window} {a q B : Ray} {e : PlaneRay} {p : Seed} {θ φ T σ : ℝ} {M : ℤ} {h : Fld U} {g : PlaneField} {d : SlitFace} {u : ℝ × ℝ}

/-- **The second line in the window is the second ray.** -/
theorem end_live (w : Twin p θ φ h a q V e B g M) (hf : N28_2Fin.Fine U q) (hV : ∀ t ≤ T, cexp ((sheets p φ B 0).pos t) ∈ points V) :
    T ∈ Alive U q ∧ ∀ t ≤ T, cexp ((sheets p φ B 0).pos t) = posAt U q t := by
  have h0 : around U 0 = U := N25_6Fin.around_zero U
  have c := w.thd T hV
  rw [h0] at c
  have hT : T ∈ Alive U q := c.dom T le_rfl
  refine ⟨hT, fun t ht => ?_⟩
  have h1 := N28_2Fin.low_alive hT ht
  have h2 : (sheets p φ B 0).pos t = deck 0 (Ray.logPath U q t) - tn M := c.pos t ht
  rw [h2, exp_shL (exp_tn M), N29_5Fin.exp_deck, hf.walks.exp_logPath h1 (hf.ne_zero h1)]

namespace Two
variable (H2 : Two U a q)
include H2

/-- A face which opens at the seed is visited from the beginning. -/
theorem end_none (hd : d.valid p U a) (ho : d.opens = none) (hT : T ∈ Ray.visitTimes U q d.C) : entry U q d.C = none := by
  refine ite_eq_right fun ⟨m, hm⟩ => ?_
  obtain ⟨h1, -, h3⟩ := (H2.visit_iff hd).1 hT
  have h4 : min (m - 1) T ∈ Ray.visitTimes U q d.C := (H2.visit_iff hd).2
    ⟨N28_2Fin.low_alive h1 (mem_Iic.2 (min_le_right _ _)), fun u hu => by simp [ho] at hu, fun v hv σ hσ => h3 v hv σ (hσ.trans_le (min_le_right _ _))⟩
  linarith [hm h4, min_le_left (m - 1) T]

/-- The visit of a face begins at its opening. -/
theorem end_some (hd : d.valid p U a) (ho : d.opens = some u) (hT : T ∈ Ray.visitTimes U q d.C) (hh : Hit U a q u σ) :
    entry U q d.C = some σ := by
  have lb : ∀ t ∈ Ray.visitTimes U q d.C, σ ≤ t := fun t ht => by
    obtain ⟨σ', h2, h3⟩ := ((H2.visit_iff hd).1 ht).2.1 u ho
    rwa [H2.hit_unique hh h3]
  have h1 : IsLeast (Ray.visitTimes U q d.C) σ := by
    refine ⟨(H2.visit_iff hd).2 ⟨hh.1, fun u' hu' => ?_, fun v hv σ' hσ' => ((H2.visit_iff hd).1 hT).2.2 v hv σ' (hσ'.trans_le (lb T hT))⟩, lb⟩
    obtain rfl := Option.some.inj (ho.symm.trans hu')
    exact ⟨σ, le_rfl, hh⟩
  exact (ite_eq_left h1.bddBelow).trans (congrArg some h1.csInf_eq)

end Two

/-- **`EndStep` from `LensFit`.** -/
theorem endStep (hLF : LensFit) : EndStep := by
  intro p θ _ U a q h H2 d hd he v N w₁ w₂ i e₀ s₀ t₀ S V e B g M w hA _ hV hcore hop htail G hM L α hL hf
  have r := H2.r
  have m := S.stg.m
  have hg₀ : e₀.generated := m.ln.fine.gen
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the plane ray has the past of the first ray
  have m' : Mate U a i.t (e.addIndex M) := mate_of_twin w m.live fun u hu => by
    have hu' := N28_2Fin.low_alive m.live hu
    rw [r.fine.walks.exp_logPath hu' (r.fine.ne_zero hu')]; exact hV u hu
  have hη : ∀ t ≤ (i.t : ℝ), e.η t = e₀.η t := fun t ht => (m'.eta r.fine ht).symm.trans (m.eta r.fine ht)
  have hlog : ∀ t ≤ (i.t : ℝ), Ray.logPath U a t = deck M (e.tipLog t) := fun t ht => by rw [m'.pos t ht, tipLog_turn]; rfl
  have hfit := S.fits w.fine hη htail
  obtain ⟨s1, s2, s3, -⟩ := Cix.same w.fine m.ln.fine hη hfit.fresh
  have hLst : Lst e i.t s₀ t₀ := end_last (n := -M) (fun t ht => by
    rw [← m.pos t ht, hlog t ht]; unfold deck; push_cast; ring) m.ln S.stg.lst
  obtain ⟨_, _, hready, -⟩ := S.cov
  obtain ⟨l, N', χ, β, hb, -, hen, hI⟩ := hLF ⟨w.fine, w.below⟩ w.part S.ok hfit hready.1 hLst
  -- the field
  obtain ⟨W, hWU, hVW, hfg⟩ := w.fld
  have hCU : d.C ≤ U := by
    obtain ⟨z₀, -, h3⟩ := hd.1
    intro z hz
    have hz : z ∈ points d.C := hz
    rw [h3] at hz; exact (connectedComponentIn_subset _ _ hz).1
  have hcV : i.cap e₀ ⊆ points V := subset_closure.trans hcore
  have hfld := end_field S.ok hg₀ S.valid hCU hL hWU (hcV.trans hVW) hfg hf.flat
  set κ := restrictField i.N.middle.inside ((i.view e₀).field p (θ 1) L α (restrictField d.C h)) with hκ
  have hmeet : ∀ s : ℚ, (s : ℝ) ∈ Icc (0 : ℝ) 1 → ∀ z ∈ H, (G κ).run s = pt z →
      i.phi e z ∈ closure (range fun u => cexp ((sheets p (θ 1) B 0).pos u)) := fun s hs z hz hze => by
    refine hM L α (by rw [s1]; exact end_brs S.ok hg₀ hL) s hs z hz ?_
    have h1 : chF p (wl p θ) (wr p θ) i e L α g = κ := by rw [← hfld]; unfold chF; rw [s1]
    rw [h1]; exact hze
  -- the curve in the lens
  obtain ⟨hFc, ρ, r1, r2, r3, r4, r5, r6⟩ := end_along w hA S.ok (by rw [s2]; exact S.valid) hb hI hf.start hf.sub hf.inj hf.dense hmeet
  rw [s2] at hFc r6
  set c : ℝ → ℂ := (sheets p (θ 1) B 0).pos with hc
  have hline : ProperLine c := w.line
  set F : ℝ → Sph := fun s => (i.view e₀).f ((G κ).run s) with hF
  have r7 : ρ 0 < ρ 1 := r2 z0 o1 one_pos
  have r8 : ρ 1 ∈ Ioo (0 : ℝ) 1 := ⟨r3.trans_lt r7, r4⟩
  set D := {s | s ∈ Icc (0 : ℝ) 1 ∧ (∃ x : ℚ, (x : ℝ) = s) ∧ (G κ).run s ∈ half} with hD
  have hDc : ∀ s ∈ D, F s ∈ pt '' i.cap e₀ := by
    rintro s ⟨-, -, z, hz, hze⟩
    refine ⟨i.phi e₀ z, mem_image_of_mem _ hz, ?_⟩
    show _ = (i.view e₀).f ((G κ).run s)
    rw [← hze, S.ok.view_val hg₀ hz]
  have hFcl : ∀ s ∈ Icc (0 : ℝ) 1, F s ∈ closure (pt '' i.cap e₀) := fun s hs =>
    ((hFc s hs).mono fun x hx => hx.1).mem_closure (hf.dense hs) hDc
  -- the line inside of the lens is in the window
  have hin : ∀ x ∈ Ioo (0 : ℝ) 1, ρ 0 ≤ x → x ≤ ρ 1 → cexp (c (lt x)) ∈ points V := fun x hx h1 h2 => by
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one r1 ⟨h1, h2⟩
    have h3 := hFcl s hs
    rw [show F s = _ from r6 s hs, exp_arc hx] at h3
    refine hcore ?_
    show _ ∈ closure (i.cap e₀)
    rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.closure_eq_preimage_closure_image]
    exact h3
  -- the opening
  have hstart : (ρ 0 = 0 ∧ d.opens = none) ∨ ∃ u σ, d.opens = some u ∧ Hit U a q u σ ∧ ρ 0 ∈ Ioo (0 : ℝ) 1 ∧ lt (ρ 0) = σ ∧
      ∀ t ≤ σ, cexp (c t) ∈ points V := by
    have hρm : ρ 0 ∈ Icc (0 : ℝ) 1 := ⟨r3, (r7.trans r4).le⟩
    have e1 : lineArc c (ρ 0) = lineArc e.tipLog s₀ := OnePoint.coe_injective (r5.symm.trans hen)
    by_cases h0 : s₀ = 0
    · refine Or.inl ⟨lineArc_injOn hline hρm z0 ?_, by rw [S.opens]; exact ite_eq_left h0⟩
      rw [e1, h0, lineArc_zero, lineArc_zero]
    · have ho : d.opens = some (lt s₀, lt t₀) := by rw [S.opens]; exact ite_eq_right h0
      have hs0 : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨hLst.s0.1.lt_of_ne' h0, hLst.s0.2⟩
      obtain ⟨σ, hσ, hσV⟩ := hop _ ho
      have hrd := reads w hσ.1 fun t ht => by
        have h1 := N28_2Fin.low_alive hσ.1 ht
        rw [H2.fine.walks.exp_logPath h1 (H2.fine.ne_zero h1)]; exact hσV t ht
      have e2 : c σ = e.tipLog (lt s₀) := by
        have h1 := (hrd σ le_rfl).symm.trans (hσ.2.trans (hlog _ (hLst.st hs0.1)))
        have h2 : c σ + tn M = e.tipLog (lt s₀) + tn M := by rw [h1]; unfold deck tn; ring
        exact add_right_cancel h2
      obtain ⟨x, hx, hxσ⟩ := N29_5Fin.exists_lt σ
      have e3 : ρ 0 = x := lineArc_injOn hline hρm (Ioo_subset_Icc_self hx) (by rw [e1, lineArc_mid hs0, lineArc_mid hx, hxσ, e2])
      refine Or.inr ⟨_, σ, ho, hσ, e3 ▸ hx, by rw [e3, hxσ], fun t ht => ?_⟩
      have h1 := N28_2Fin.low_alive hσ.1 ht
      have h2 : cexp (c t) = posAt U q t := by
        rw [← H2.fine.walks.exp_logPath h1 (H2.fine.ne_zero h1), hrd t ht, Complex.exp_add, exp_tn, mul_one]
      rw [h2]; exact hσV t ht
  have hall : ∀ t ≤ lt (ρ 1), cexp (c t) ∈ points V := fun t ht => by
    obtain ⟨x, hx, rfl⟩ := N29_5Fin.exists_lt t
    have hx1 := (lt_strictMono.le_iff_le hx r8).1 ht
    rcases hstart with ⟨h1, -⟩ | ⟨u, σ, -, -, h1, h2, h3⟩
    · exact hin x hx (h1.trans_le hx.1.le) hx1
    · rcases le_total (ρ 0) x with h4 | h4
      · exact hin x hx h4 hx1
      · exact h3 _ (h2 ▸ lt_strictMono.monotoneOn hx h1 h4)
  obtain ⟨hT, hpos⟩ := end_live w H2.fine hall
  -- the end of the curve is a time of the visit
  have hvis : lt (ρ 1) ∈ Ray.visitTimes U q d.C := by
    refine ⟨?_, hT⟩
    have hsub : Ioi 0 ∩ D ⊆ Icc (0 : ℝ) 1 := fun s hs => hs.2.1
    have hcl : (1 : ℝ) ∈ closure (Ioi 0 ∩ D) := isOpen_Ioi.inter_closure ⟨mem_Ioi.2 one_pos, hf.dense o1⟩
    have hct : ContinuousWithinAt (fun s => lt (ρ s)) (Ioi 0 ∩ D) 1 :=
      (continuousOn_lt.continuousAt (Ioo_mem_nhds r8.1 r8.2)).comp_continuousWithinAt ((r1 1 o1).mono hsub)
    refine hct.mem_closure hcl fun s hs => ?_
    have h1 : ρ s ≤ ρ 1 := r2.monotoneOn hs.2.1 o1 hs.2.1.2
    have h2 : ρ s ∈ Ioo (0 : ℝ) 1 := ⟨r3.trans_lt (r2 z0 hs.2.1 hs.1), h1.trans_lt r4⟩
    have h3 : lt (ρ s) ≤ lt (ρ 1) := lt_strictMono.monotoneOn h2 r8 h1
    refine mem_inFace.2 ⟨N28_2Fin.low_alive hT h3, ?_⟩
    obtain ⟨y, hy, hye⟩ := hDc s hs.2
    rw [show F s = _ from r6 s hs.2.1, exp_arc h2, hpos _ h3] at hye
    rw [← OnePoint.coe_injective hye]
    have h4 : i.cap e₀ ⊆ points d.C := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨y', hy', hye'⟩ := S.valid.2.2.2.2.1.2.2.1.mapsTo (mem_image_of_mem pt hz)
      rw [S.ok.view_val hg₀ hz] at hye'
      rw [← OnePoint.coe_injective hye']; exact S.valid.1 hy'
    exact h4 hy
  have hent : entry U q d.C = if ρ 0 = 0 then none else some (lt (ρ 0)) := by
    rcases hstart with ⟨h1, h2⟩ | ⟨u, σ, h1, h2, h3, h4, -⟩
    · rw [ite_eq_left h1]; exact H2.end_none hd h2 hvis
    · rw [ite_eq_right h3.1.ne', h4]; exact H2.end_some hd h1 hvis h2
  have hcut := (end_cut H2.fine hT hpos r3 r8 r7 rfl r1 r2.monotoneOn rfl rfl r6).2
  rw [← hent] at hcut
  have hjoin : (Curve.const ((i.view e₀).f (pt 0))).join ((G κ).map (i.view e₀).f) = Curve.ofFun F := by
    have h1 : F 0 = (i.view e₀).f (pt 0) := congrArg (i.view e₀).f hf.start
    rw [← h1]; exact end_join hFc
  obtain ⟨n, hn⟩ := H2.upto_cofinal he hvis
  refine ⟨n, ?_⟩
  rw [hjoin, show Curve.ofFun F = _ from hcut]
  exact H2.pieces_prefix (H2.upto_visit hd he n) hn (Two.entry_le hvis)

end IGBlueprint.Lib.N37_4Fin
