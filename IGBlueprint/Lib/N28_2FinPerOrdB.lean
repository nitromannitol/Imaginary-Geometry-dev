import IGBlueprint.Lib.N28_2FinPerOrdA
import IGBlueprint.Lib.N28_2FinPerSeen

/-!
# Node 28.2, persistence: two ordinary rays in one sample, second part

`pairLand_of_seen`: if every frame of two passages is seen in the reference gate from both sides, then the landing
of the second passage on the first one is read from the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2FinPer

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_5Fin (Lead GoodLine GateFacts regions regions_open)
open IGBlueprint.Lib.N28_2Fin (IsPath ratC)

variable {k : ℝ} {C : GateChart} {A c a b : Passage} {τ₀ τ₁ : ℝ → ℝ} {s₀ s₁ t₀ t₁ x y : ℝ} {m n : ℤ}

/-- Before the first contact of the passages the gate lines do not meet either. -/
theorem gate_miss (hA : Lead k C A a τ₀ s₀ s₁ m) (hc : Lead k C c b τ₁ t₀ t₁ n)
    (ga : GoodLine a x) (gb : GoodLine b y) (hxy : x ≠ y) {t' : ℝ} (ht' : t' ∈ Ioo t₀ t₁)
    (hfirst : ∀ v ∈ Ioo t₀ t', c.pos v ∉ A.pos '' Icc s₀ s₁) :
    ∀ v ∈ Ico 0 (τ₁ t'), ∀ s ∈ Icc 0 (τ₀ s₁), a.pos s ≠ b.pos v := by
  have hreal : ∀ {w : ℂ} {r : ℝ}, w ∈ H → w ≠ r := by
    rintro w r hw rfl
    exact absurd hw (by show ¬ (0 : ℝ) < ((r : ℂ)).im; simp)
  intro v hv s hs he
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hA.lt.le hA.cont (by rw [hA.zero]; exact hs)
  obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc ht'.1.le (hc.cont.mono (Icc_subset_Icc le_rfl ht'.2.le))
    (by rw [hc.zero]; exact ⟨hv.1, hv.2.le⟩)
  have hrt : r < t' := lt_of_le_of_ne hr.2 fun h => by rw [h] at hv; exact lt_irrefl _ hv.2
  rcases hu.1.eq_or_lt with rfl | hu1 <;> rcases hr.1.eq_or_lt with rfl | hr1
  · rw [hA.zero, hc.zero, ga.2.1, gb.2.1] at he
    exact hxy (Complex.ofReal_injective he)
  · rw [hA.zero, ga.2.1] at he
    exact hreal (hc.up ⟨hr1, hrt.le.trans ht'.2.le⟩) he.symm
  · rw [hc.zero, gb.2.1] at he
    exact hreal (hA.up ⟨hu1, hu.2⟩) he
  · refine hfirst r ⟨hr1, hrt⟩ ⟨u, hu, ?_⟩
    rw [← hA.pos u ⟨hu1, hu.2⟩, he, hc.pos r ⟨hr1, hrt.le.trans ht'.2.le⟩]

/-- **Landings of two passages which are seen in the reference gate.** -/
theorem pairLand_of_seen {𝒩 : Set Nest} (hv : ∀ N ∈ 𝒩, N.valid) {U : Window} {h : Fld U} (pa : IsPath A) (pc : IsPath c)
    (hS : ∀ D₀ ∈ regions, Bornology.IsBounded D₀ → closure D₀ ⊆ points U → ∀ s₀ s₁ t₀ t₁ : ℚ, Frm D₀ A c s₀ s₁ t₀ t₁ →
      ∀ e : Side, ∃ Φ, Seen 𝒩 k h A c e s₀ s₁ t₀ t₁ Φ) : PairLand 𝒩 k h A c := by
  intro D₀ hD₀ hDb hDU s₀ s₁ t₀ t₁ hF T hT hend s' hs' t' ht' hst hfirst
  have ht'1 : t' ∈ Ioo (t₀ : ℝ) t₁ := ⟨ht'.1, ht'.2.trans_lt hT.2⟩
  -- the times of the frame
  have hs₀I : (s₀ : ℝ) ∈ A.I := by
    obtain ⟨p, hp, -⟩ := hF.reach
    obtain ⟨_, ⟨u, hu, -⟩⟩ := closure_nonempty_iff.1 ⟨p, hp⟩
    exact pa.ord.out hu.1 hF.mem ⟨hu.2, hF.lt.le⟩
  have ht₀I : (t₀ : ℝ) ∈ c.I := by
    obtain ⟨p, hp, -⟩ := hF.reach'
    obtain ⟨_, ⟨u, hu, -⟩⟩ := closure_nonempty_iff.1 ⟨p, hp⟩
    exact pc.ord.out hu.1 hF.mem' ⟨hu.2, hF.lt'.le⟩
  have hAI : Icc (s₀ : ℝ) s₁ ⊆ A.I := pa.ord.out hs₀I hF.mem
  have hcI : Icc (t₀ : ℝ) t₁ ⊆ c.I := pc.ord.out ht₀I hF.mem'
  have hpair : A.pairedAt c s' t' :=
    ⟨pa.arc _ (hAI (Ioo_subset_Icc_self hs')), pc.arc _ (hcI (Ioo_subset_Icc_self ht'1)), hst⟩
  -- the side of the arrival
  obtain ⟨f, hf⟩ := exists_straight hpair.1
  obtain ⟨e, he⟩ := exists_fromSide hf hpair ⟨min (s' - s₀) (s₁ - s'), lt_min (sub_pos.2 hs'.1) (sub_pos.2 hs'.2), by
    filter_upwards [Ioo_mem_nhdsLT ht'.1] with v hv h1
    refine hfirst v hv (image_mono (Icc_subset_Icc ?_ ?_) h1)
    · linarith [min_le_left (s' - s₀) (s₁ - s')]
    · linarith [min_le_right (s' - s₀) (s₁ - s')]⟩
  have hfs : f.fromSide e c t' := ⟨he.mono fun _ h => h.le, he.frequently⟩
  obtain ⟨Φ, S⟩ := hS D₀ hD₀ hDb hDU s₀ s₁ t₀ t₁ hF e
  -- the contacts
  have hinner : ∀ s ∈ Icc (s₀ : ℝ) s₁, ∀ t ∈ Icc (t₀ : ℝ) T, A.pos s = c.pos t → s ∈ Ioo (s₀ : ℝ) s₁ := by
    intro s hs t ht h1
    refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
    · rintro rfl
      exact disjoint_left.1 hF.cross' ⟨t, ⟨ht.1, ht.2.trans hT.2.le⟩, h1.symm⟩ (subset_closure ⟨_, ⟨hs₀I, mem_Iic.2 le_rfl⟩, rfl⟩)
    · rintro rfl
      exact hend ⟨t, ht, h1.symm⟩
  set K : Set ℂ := A.pos '' Icc (s₀ : ℝ) s₁ ∩ c.pos '' Icc (t₀ : ℝ) T with hK
  have hKc : IsCompact K := (isCompact_Icc.image_of_continuousOn (pa.cont.mono hAI)).inter
    (isCompact_Icc.image_of_continuousOn (pc.cont.mono ((Icc_subset_Icc le_rfl hT.2.le).trans hcI)))
  have hKΦ : K ⊆ Φ '' H := by
    rintro _ ⟨⟨s, hs, rfl⟩, t, ht, h1⟩
    exact S.arc ⟨s, Ioo_subset_Ioc_self (hinner s hs t ht h1.symm), rfl⟩
  have hbc : ContinuousOn (back Φ) (Φ '' H) := (back_diff S.diff S.inj).continuousOn
  obtain ⟨L, hLc, hKL, hLH⟩ := exists_compact_between (hKc.image_of_continuousOn (hbc.mono hKΦ)) isOpen_H (by
    rintro _ ⟨p, hp, rfl⟩; exact back_mem (hKΦ hp))
  obtain ⟨α, β, C, h₀, τ₀, τ₁, m, n, rfl, hLO, hcap, hl, hφ, hfield, la, lc, hG⟩ := S.read L hLH hLc
  set g := gateOf k 0 e.sign α β with hg
  set a := g.first k h₀ with ha
  set b := g.second k h₀ with hb
  have ga : GoodLine a 0 := hG.facts.line₁
  have gb : GoodLine b e.sign := hG.facts.line₂
  have hxy : (0 : ℝ) ≠ e.sign := by cases e <;> simp [Side.sign]
  have hs1 : (s₁ : ℝ) ∈ Icc (s₀ : ℝ) s₁ := right_mem_Icc.2 hF.lt.le
  have hS1 : τ₀ s₁ ∈ Ioo (0 : ℝ) 1 := la.mem ⟨hF.lt, le_rfl⟩
  -- the closed first line near the contacts
  have hDa' : a.pos '' Ioc 0 (τ₀ s₁) ⊆ a.earlier 1 := by
    rintro _ ⟨u, hu, rfl⟩
    refine subset_closure ⟨u, ⟨?_, (hu.2.trans_lt hS1.2).le⟩, rfl⟩
    rw [ga.I]; exact ⟨hu.1, hu.2.trans_lt hS1.2⟩
  set W : Set ℂ := interior L ∩ interior {w | w ∈ a.earlier 1 → w ∈ a.pos '' Ioc 0 (τ₀ s₁)} with hW
  have hKW : back C.map '' K ⊆ W := by
    refine fun w hw => ⟨hKL hw, ?_⟩
    obtain ⟨_, ⟨⟨s, hs, rfl⟩, t, ht, h1⟩, rfl⟩ := hw
    have hsi := hinner s hs t ht h1.symm
    have hsi' := Ioo_subset_Ioc_self hsi
    rw [← la.pos s hsi', back_map S.inj (la.up hsi')]
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [hG.near (τ₀ s) (la.mem hsi') (la.up hsi') (τ₀ s₁)
      ⟨la.mono (Ioo_subset_Icc_self hsi) hs1 hsi.2, hS1.2⟩] with z hz hze
    obtain ⟨r, hr, h2⟩ := hz hze
    exact ⟨r, ⟨hr.1, hr.2.le⟩, h2⟩
  set B : Set ℂ := (C.map '' H ∩ back C.map ⁻¹' W) \ {c.pos t₁} with hB
  have hBo : IsOpen B :=
    (hbc.isOpen_inter_preimage S.isOpen (isOpen_interior.inter isOpen_interior)).sdiff isClosed_singleton
  have hKB : K ⊆ B := by
    refine fun p hp => ⟨⟨hKΦ hp, hKW ⟨p, hp, rfl⟩⟩, ?_⟩
    rintro rfl
    obtain ⟨t, ht, h1⟩ := hp.2
    have h2 := hF.inj' (show t ∈ Icc (t₀ : ℝ) t₁ from ⟨ht.1, ht.2.trans hT.2.le⟩) (right_mem_Icc.2 hF.lt'.le) h1
    rw [h2] at ht
    exact absurd ht.2 (not_le.2 hT.2)
  -- small domains
  have hBcap : B ⊆ C.map '' points C.cap := by
    rintro p ⟨⟨h1, h2⟩, -⟩
    exact ⟨back C.map p, hLO (interior_subset h2.1), back_eq h1⟩
  have hBa : ∀ w ∈ H, C.map w ∈ B → w ∈ a.earlier 1 → w ∈ a.pos '' Ioc 0 (τ₀ s₁) := by
    rintro w hw ⟨⟨-, h2⟩, -⟩ h3
    have h4 := interior_subset h2.2
    rw [mem_ofPred_eq, back_map S.inj hw] at h4
    exact h4 h3
  have hBH : B ⊆ C.map '' H := fun p hp => hp.1.1
  have hCU : MapsTo C.map (points C.cap) (points U) := fun w hw => S.maps (hcap hw)
  -- the first contact in the gate
  have hσ' : τ₀ s' ∈ Ioo (0 : ℝ) 1 := la.mem (Ioo_subset_Ioc_self hs')
  have hτ' : τ₁ t' ∈ Ioo (0 : ℝ) 1 := lc.mem (Ioo_subset_Ioc_self ht'1)
  have hcon : a.pos (τ₀ s') = b.pos (τ₁ t') := (N27_5Fin.contact_iff hφ la lc hs' ht'1).1 hst
  have hmiss : ∃ Q ∈ Ioo (τ₀ s') 1, ∀ v ∈ Ico 0 (τ₁ t'), ∀ s ∈ Icc 0 Q, a.pos s ≠ b.pos v :=
    ⟨τ₀ s₁, ⟨la.mono (Ioo_subset_Icc_self hs') hs1 hs'.2, hS1.2⟩, gate_miss la lc ga gb hxy ht'1 hfirst⟩
  have hfrom : ∃ f : Flattening, f.straight a (τ₀ s') ∧ f.fromSide e b (τ₁ t') := by
    obtain ⟨F, hF'⟩ := exists_straight (ga.localArc hσ')
    exact ⟨F, hF', (N27_5Fin.fromSide_iff hφ la lc ga gb hs' ht'1 hst hF' hf e).2 hfs⟩
  -- the reading from a gate landing on the side `e.opp`
  have hHD : ∀ {D Z : Set ℂ} {p : ℂ} {χ : ℂ → ℂ}, BijOn χ H (cellOf D Z p) → MapsTo χ H D := fun h1 w hw =>
    (connectedComponentIn_subset _ _ (h1.mapsTo hw)).1
  -- landings at a contact, in the gate
  have hgate : g.ordered k e → ∀ D ∈ regions, D ⊆ B → ∀ N ∈ 𝒩, ∀ (i : ℚ × ℚ), ∀ τ ∈ Icc t' T,
      c.pos τ ∈ A.pos '' Icc (s₀ : ℝ) s₁ → (∃ r ∈ Ico (t₀ : ℝ) τ, ∀ v ∈ Ioo r τ, c.pos v ∉ A.pos '' Icc (s₀ : ℝ) s₁) →
      ∀ (E : Side) (χ : ℂ → ℂ) (ω : ℂ → ℝ),
        Lands (pre C.map D) (a.earlier 1 ∪ b.earlier (τ₁ τ)) (back C.map (ratC i)) N E b.pos (τ₁ τ) χ → Lift H χ ω →
          ∃ σ' ∈ Ioo (0 : ℝ) 1, LandRead k N E χ ω h₀ b.pos (τ₁ τ) σ' := by
    intro ho D hD hDB N hN i τ hτ hmem ⟨r, hr, hgap⟩ E χ ω hL hω
    have hτ1 : τ ∈ Ioo (t₀ : ℝ) t₁ := ⟨ht'.1.trans_le hτ.1, hτ.2.trans_lt hT.2⟩
    have hτg : τ₁ τ ∈ Ioo (0 : ℝ) 1 := lc.mem (Ioo_subset_Ioc_self hτ1)
    obtain ⟨s, hs, h1⟩ := hmem
    have hsi := hinner s hs τ ⟨hτ1.1.le, hτ.2⟩ h1
    have hsi' := Ioo_subset_Ioc_self hsi
    have hco : a.pos (τ₀ s) = b.pos (τ₁ τ) := (N27_5Fin.contact_iff hφ la lc hsi hτ1).1 h1
    have hin : b.pos (τ₁ τ) ∈ a.earlier 1 := by
      rw [← hco]
      exact hDa' ⟨τ₀ s, ⟨la.pos_of hsi', la.mono.monotoneOn (Ioo_subset_Icc_self hsi) hs1 hsi.2.le⟩, rfl⟩
    have hgap' : ∃ r ∈ Ioo 0 (τ₁ τ), ∀ v ∈ Ioo r (τ₁ τ), b.pos v ∉ a.earlier 1 := by
      have h2 : ∀ᶠ v in 𝓝[<] (τ₁ τ), b.pos v ∉ a.earlier 1 := by
        rw [← lc.map_lt hτ1, eventually_map]
        have h3 : Tendsto (fun v => b.pos (τ₁ v)) (𝓝[<] τ) (𝓝 (a.pos (τ₀ s))) := by
          rw [hco]
          exact ((localArc_continuousAt (gb.localArc hτg)).tendsto.comp (lc.tendsto hτ1)).mono_left nhdsWithin_le_nhds
        filter_upwards [h3.eventually (hG.near (τ₀ s) (la.mem hsi') (la.up hsi') (τ₀ s₁)
          ⟨la.mono (Ioo_subset_Icc_self hsi) hs1 hsi.2, hS1.2⟩), Ioo_mem_nhdsLT hr.2] with v h4 h5 h6
        obtain ⟨u, hu, h7⟩ := h4 h6
        have hv' : v ∈ Ioc (t₀ : ℝ) t₁ := ⟨hr.1.trans_lt h5.1, h5.2.le.trans hτ1.2.le⟩
        have h8 := (piece_pull S.inj la ⟨hF.lt, le_rfl⟩ (b.pos (τ₁ v)) (lc.up hv')).1 ⟨u, ⟨hu.1, hu.2.le⟩, h7⟩
        rw [lc.pos v hv'] at h8
        exact hgap v h5 (image_mono Ioc_subset_Icc_self h8)
      obtain ⟨l, hl1, hl2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hτg.1).1 (inter_mem h2 (Ioo_mem_nhdsLT hτg.1))
      refine ⟨max l (τ₁ τ / 2), ⟨lt_max_of_lt_right (half_pos hτg.1), max_lt hl1 (half_lt_self hτg.1)⟩, fun v hv => ?_⟩
      exact (hl2 ⟨(le_max_left _ _).trans_lt hv.1, hv.2⟩).1
    have hE : E = e.opp := hG.side ho _ hτg hin hgap' _ _ N E χ (isOpen_pre S.diff (regions_open hD)) (fun w hw => hw.1)
      (hv N hN) hL
    subst hE
    exact hG.land ho D hD N hN i _ hτg hin hgap' χ ω hL hω
  refine ⟨B, hBo, hKB, ?_, ?_⟩
  · -- the arc is ahead
    intro D hD hDB N hN i E χ ω hL hω hbank
    have hDΦ : D ⊆ C.map '' H := hDB.trans hBH
    have hχD := hHD hL.bij
    have hwall := wall_pull S.inj la lc gb (D := D) (fun w hw h1 => hBa w hw (hDB h1)) hDa' ht'1
    have hL' := ahead_pull S.diff S.inj hDΦ hwall (hv N hN) hL (twin_of_lead lc ht'1) (twin_of_lead la hs')
    have hω' := lift_pull S.diff S.inj hl hL.holo (fun w hw => hDΦ (hχD hw)) hω
    have hfi : coordField N.middle.inside (back C.map ∘ χ) (fun u => ω u - C.arg (back C.map (χ u))) (chi k) h₀ =
        coordField N.middle.inside χ ω (chi k) h :=
      field_pull S.diff S.inj hl hL.holo hL.bij.injOn hω hcap hCU hfield (N4_1.inside_le_hWin (hv N hN).2.1)
        fun w hw => hBcap (hDB (hχD (N4_1.inside_le_hWin (hv N hN).2.1 hw)))
    have hbank' : Banked k N E (back C.map ∘ χ) (fun u => ω u - C.arg (back C.map (χ u))) h₀ := by
      unfold Banked at hbank ⊢; rw [hfi]; exact hbank
    have hland := hG.ahead D hD N hN i _ hσ' _ hτ' hcon hmiss hfrom E _ _ hL' hω' hbank'
    obtain ⟨ho, -⟩ := hG.first _ hσ' _ hτ' hcon hmiss hfrom _ _ N E _ (isOpen_pre S.diff (regions_open hD))
      (fun w hw => hw.1) (hv N hN) hland
    exact spot_read S.diff S.inj hl hcap hCU hfield lc (hDB.trans hBcap) (fun h1 => (hDB h1).2 rfl) (hv N hN) ht'1
      hL.holo hL.bij.injOn hχD hL.maps hω (hgate ho D hD hDB N hN i t' ⟨le_rfl, ht'.2⟩
        ⟨s', Ioo_subset_Icc_self hs', hst⟩ ⟨t₀, ⟨le_rfl, ht'.1⟩, hfirst⟩ E _ _ hland hω')
  · -- a landing at the first contact
    rintro ⟨D', hD', hDB', N', hN', i', e', χ', hL₀⟩ D hD hDB N hN i E τ hτ hmem hgap χ ω hL hω
    have hτ1 : τ ∈ Ioo (t₀ : ℝ) t₁ := ⟨ht'.1.trans_le hτ.1, hτ.2.trans_lt hT.2⟩
    have hw₀ := wall_pull S.inj la lc gb (D := D') (fun w hw h1 => hBa w hw (hDB' h1)) hDa' ht'1
    have hL₀' := lands_pull S.diff S.inj (hDB'.trans hBH) hw₀ (hv N' hN') hL₀ (twin_of_lead lc ht'1)
    obtain ⟨ho, -⟩ := hG.first _ hσ' _ hτ' hcon hmiss hfrom _ _ N' e' _ (isOpen_pre S.diff (regions_open hD'))
      (fun w hw => hw.1) (hv N' hN') hL₀'
    exact spot_land S.diff S.inj hl hcap hCU hfield la lc gb (hDB.trans hBcap) (fun w hw h1 => hBa w hw (hDB h1)) hDa'
      (fun h1 => (hDB h1).2 rfl) (hv N hN) hτ1 hL hω fun χ'' ω'' => hgate ho D hD hDB N hN i τ hτ hmem hgap E χ'' ω''

end IGBlueprint.Lib.N28_2FinPer
