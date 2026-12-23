import IGBlueprint.Lib.N27_3K5Facts
import IGBlueprint.Lib.N28_2FinFine

/-!
# Node 27.3, piece K5: the rule at a first contact of two cut passages

`rule_of_cut`: two passages are led by the two lines of one gate field, for each side of the second root.
At a contact which the incoming passage reaches without meeting the receiver before, the frozen rule holds.
The verdict is proved for the two pieces with the argument of the gate lines (`clip`) and goes back to the
passages because it only uses arguments of nearby times (`verdict_back`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K5

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N27_4Fin (Rides)
open IGBlueprint.Lib.N27_5Fin (Cut Lead GoodLine regions model gap_near contact_iff gate_paired sides
  gate_offset)
open IGBlueprint.Lib.N28_2Fin (IsPath Fine Co sameOut_iff locArc_of)
open InteractingSLE (IsInteriorAvailableContact)

/-! ### Clocks -/

section Clocks

variable {α β : ℝ → ℂ} {σ τ : ℝ → ℝ} {s u t v p : ℝ}

/-- A clock with prescribed values. -/
theorem clock_of (hc : ContinuousOn σ (Icc s u)) (hm : StrictMonoOn σ (Icc s u)) (hsu : s ≤ u)
    (he : ∀ r ∈ Icc s u, β (σ r) = α r) :
    ∃ σ' τ, Clock α β σ' τ s u (σ s) (σ u) ∧ EqOn σ' σ (Icc s u) := by
  obtain ⟨σ', τ, h⟩ := Follow.clock (α := fun r => (σ r : ℂ)) (β := fun x => (x : ℂ))
    ⟨σ, hc, hm, rfl, rfl, fun _ _ => rfl⟩ hsu
  have h1 : EqOn σ' σ (Icc s u) := fun r hr => Complex.ofReal_injective (h.eq r hr)
  exact ⟨σ', τ, ⟨h.c₁, h.m₁, h.c₂, h.m₂, h.a₁, h.a₂, h.l, h.r, fun r hr => by rw [h1 hr, he r hr]⟩, h1⟩

theorem clock_left (h : Clock α β σ τ s u t v) (hp : p ∈ Ioo s u) :
    Tendsto σ (𝓝[<] p) (𝓝[<] (σ p)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(h.contAt hp).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp.1)] with r h1 h2
  exact h.m₁ ⟨le_of_lt h2, (lt_trans h1 hp.2).le⟩ ⟨hp.1.le, hp.2.le⟩ h1

/-- A straightening in the other clock. -/
theorem clock_straight {F : ℂ → ℂ} {d : ℝ} (h : Clock α β σ τ s u t v) (hp : p ∈ Ioo s u)
    (h1 : Straight F β (σ p) d) : ∃ d', Straight F α p d' := by
  have e1 := (h.contAt hp).preimage_mem_nhds (Icc_mem_nhds (sub_lt_self (σ p) h1.pos)
    (lt_add_of_pos_right (σ p) h1.pos))
  obtain ⟨d₁, hd₁, f₁⟩ := Metric.mem_nhds_iff.1 (inter_mem e1 (Ioo_mem_nhds hp.1 hp.2))
  rw [Real.ball_eq_Ioo] at f₁
  have g : ∀ r ∈ Icc (p - d₁ / 2) (p + d₁ / 2),
      σ r ∈ Icc (σ p - d) (σ p + d) ∧ r ∈ Icc s u := fun r hr => by
    have := f₁ (show r ∈ Ioo (p - d₁) (p + d₁) from ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    exact ⟨this.1, this.2.1.le, this.2.2.le⟩
  refine ⟨d₁ / 2, half_pos hd₁, ?_, fun r hr r' hr' hrr => ?_, fun r hr => ?_⟩
  · have := h1.zero
    rwa [h.eq p ⟨hp.1.le, hp.2.le⟩] at this
  · have := h1.mono (g r hr).1 (g r' hr').1 (h.m₁ (g r hr).2 (g r' hr').2 hrr)
    simpa only [h.eq r (g r hr).2, h.eq r' (g r' hr').2] using this
  · have := h1.real (σ r) (g r hr).1
    rwa [h.eq r (g r hr).2] at this

end Clocks

variable {k : ℝ} {C : GateChart} {a b v w : Passage} {τ σ : ℝ → ℝ} {s₀ s₁ t₀ t₁ s t x y : ℝ} {m n : ℤ}
  {e : Side}

/-! ### The verdict for the pieces -/

/-- The piece on `(s₀, s₁]` with the argument read from the gate line. -/
def clip (a v : Passage) (τ : ℝ → ℝ) (C : GateChart) (n : ℤ) (s₀ s₁ : ℝ) : Passage :=
  { model a v τ C n with I := Ioc s₀ s₁ }

theorem clip_view (h : Lead k C a v τ s₀ s₁ n) (hv : GoodLine v x) :
    View C.map C.turn (clip a v τ C n s₀ s₁) (v.pos ∘ τ) (fun u w => v.arg (τ u) (τ w)) n s₀ s₁ :=
  let V := h.view hv
  ⟨V.lt, subset_rfl, V.cont, V.inj, V.real, V.up, V.pos, V.sec, V.start, V.arg⟩

theorem clip_tidy (h : Lead k C a v τ s₀ s₁ n) (hv : GoodLine v x) (hφ : IsChart C.map C.turn) :
    Tidy (clip a v τ C n s₀ s₁) :=
  ⟨ordConnected_Ioc, (clip_view h hv).posCont hφ, (clip_view h hv).posInj hφ⟩

section Pair

variable (hφ : IsChart C.map C.turn) (ha : Lead k C a v τ s₀ s₁ m) (hb : Lead k C b w σ t₀ t₁ n)
  (hv : GoodLine v x) (hw : GoodLine w y)
include hφ ha hb hv hw

theorem clip_co {p q : ℝ} (hp : p ∈ Ioo s₀ s₁) (hq : q ∈ Ioo t₀ t₁) (h : Co a.pos b.pos p q)
    {A B : Set ℝ} (hA : A ∈ 𝓝 p) (hB : B ∈ 𝓝 q) :
    ∃ u ∈ A, ∃ r ∈ B, p < u ∧ q < r ∧ a.piece p u = b.piece q r :=
  h.arcs (locArc_of (ha.localArc hv hφ hp)) (locArc_of (hb.localArc hw hφ hq)) hA hB

theorem noCommon_back (pa : IsPath a) (pb : IsPath b) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁)
    (h : (clip a v τ C m s₀ s₁).noCommonNear (clip b w σ C n t₀ t₁) s t) : a.noCommonNear b s t := by
  obtain ⟨N, hN, V, hV, h⟩ := h
  refine ⟨N ∩ Ioo s₀ s₁, inter_mem hN (Ioo_mem_nhds hs.1 hs.2), V ∩ Ioo t₀ t₁,
    inter_mem hV (Ioo_mem_nhds ht.1 ht.2), fun p hp q hq hc => h p hp.1 q hq.1 ?_⟩
  have h1 := (sameOut_iff pa pb (ha.sub (Ioo_subset_Ioc_self hp.2)) (hb.sub (Ioo_subset_Ioc_self hq.2))).1 hc
  obtain ⟨u, hu, r, hr, h2, h3, h4⟩ := clip_co hφ ha hb hv hw hp.2 hq.2 h1 (Ioo_mem_nhds hp.2.1 hp.2.2)
    (Ioo_mem_nhds hq.2.1 hq.2.2)
  exact ⟨u, Ioo_subset_Ioc_self hu, r, Ioo_subset_Ioc_self hr, h2, h3, h4⟩

theorem matchedOut_back (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁)
    (h : (clip a v τ C m s₀ s₁).matchedOut (clip b w σ C n t₀ t₁) k s t) : a.matchedOut b k s t := by
  obtain ⟨u, hu, r, hr, hsu, htr, hpc, hag⟩ := h
  have hu' : u ∈ Ioc s₀ s₁ := hu
  have hr' : r ∈ Ioc t₀ t₁ := hr
  have h1 : Co a.pos b.pos s t :=
    Co.of_arc (locArc_of (ha.localArc hv hφ hs)) (locArc_of (hb.localArc hw hφ ht)) hsu htr
      ((clip_tidy ha hv hφ).cont.mono fun z hz => (⟨hs.1.trans_le hz.1, hz.2.trans hu'.2⟩ : z ∈ Ioc s₀ s₁))
      ((clip_tidy hb hw hφ).cont.mono fun z hz => (⟨ht.1.trans_le hz.1, hz.2.trans hr'.2⟩ : z ∈ Ioc t₀ t₁)) hpc
  obtain ⟨u', hu1, r', hr1, h2, h3, h4⟩ := clip_co hφ ha hb hv hw hs ht h1 (Ioo_mem_nhds hs.1 hsu)
    (Ioo_mem_nhds ht.1 htr)
  refine ⟨u', ha.sub ⟨hu1.1, hu1.2.le.trans hu'.2⟩, r', hb.sub ⟨hr1.1, hr1.2.le.trans hr'.2⟩, h2, h3, h4,
    fun p hp q hq hpq => ?_⟩
  have sp : Icc s u' ⊆ Icc s u := Icc_subset_Icc le_rfl hu1.2.le
  have sq : Icc t r' ⊆ Icc t r := Icc_subset_Icc le_rfl hr1.2.le
  have np := ha.near (s := p) ⟨hs.1.trans_le hp.1, (hp.2.trans_lt hu1.2).trans_le hu'.2⟩
  have nq := hb.near (s := q) ⟨ht.1.trans_le hq.1, (hq.2.trans_lt hr1.2).trans_le hr'.2⟩
  have c1 : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1, z.2.1)) (𝓝 ((p, q), (p, q))) (𝓝 (p, p)) :=
    Continuous.tendsto (by fun_prop) ((p, q), (p, q))
  have c2 : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.2, z.2.2)) (𝓝 ((p, q), (p, q))) (𝓝 (q, q)) :=
    Continuous.tendsto (by fun_prop) ((p, q), (p, q))
  filter_upwards [hag p (sp hp) q (sq hq) hpq, c1.eventually np, c2.eventually nq] with z h5 h6 h7
  intro _ _ k1 k2 k3 k4 k5 k6 k7 k8
  have h8 := h5 (sp k1) (sq k2) (sp k3) (sq k4) k5 k6 k7 k8
  have h9 : a.offset + chi k * (model a v τ C m).arg z.1.1 z.2.1 =
    b.offset + chi k * (model b w σ C n).arg z.1.2 z.2.2 := h8
  rwa [h6 k5, h7 k6] at h9

/-- **The verdict goes back to the passages.** -/
theorem verdict_back (pa : IsPath a) (pb : IsPath b) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁)
    (hst : a.pos s = b.pos t) {D : ℝ}
    (h : Verdict (clip a v τ C m s₀ s₁) (clip b w σ C n t₀ t₁) k s t e D) : Verdict a b k s t e D := by
  refine ⟨fun f hf hfs d => ?_, h.low, h.high, h.raises, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · exact (gap_near (a := a) (a' := clip a v τ C m s₀ s₁) (b := b) (b' := clip b w σ C n t₀ t₁)
      rfl rfl rfl rfl (ha.near hs) (hb.near ht) f e k d).symm.trans (h.gap f hf hfs d)
  · exact ⟨noCommon_back hφ ha hb hv hw pa pb hs ht (h.neg h1).1, (h.neg h1).2⟩
  · exact ⟨matchedOut_back hφ ha hb hv hw hs ht (h.zero h1).1, (h.zero h1).2⟩
  · obtain ⟨⟨-, h2⟩, h3⟩ := h.pos h1
    exact ⟨⟨N27_5Fin.paired hφ ha hb hv hw hs ht hst, h2⟩, noCommon_back hφ ha hb hv hw pa pb hs ht h3⟩

/-! ### The contact of the gate lines -/

omit hφ in
/-- The incoming gate line has not met the whole piece of the receiver before the contact. -/
theorem gate_miss (hxy : x ≠ y) (ht : t ∈ Ioo t₀ t₁)
    (hd : Disjoint (b.pos '' Ioo t₀ t) (a.pos '' Ioc s₀ s₁)) :
    ∀ u ∈ Icc s₀ s₁, ∀ r ∈ Ico t₀ t, v.pos (τ u) ≠ w.pos (σ r) := by
  have hα0 : v.pos (τ s₀) = x := by rw [ha.zero]; exact hv.2.1
  have hβ0 : w.pos (σ t₀) = y := by rw [hb.zero]; exact hw.2.1
  have hreal : ∀ r : ℝ, ((r : ℝ) : ℂ) ∉ H := fun r h => by
    have h1 : 0 < ((r : ℝ) : ℂ).im := h
    simp at h1
  intro u hu r hr h
  rcases hu.1.eq_or_lt with rfl | hu1
  · rw [hα0] at h
    rcases hr.1.eq_or_lt with rfl | hr1
    · rw [hβ0] at h
      exact hxy (Complex.ofReal_injective h)
    · exact hreal x (h ▸ hb.up ⟨hr1, (hr.2.trans ht.2).le⟩)
  · rcases hr.1.eq_or_lt with rfl | hr1
    · rw [hβ0] at h
      exact hreal y (h ▸ ha.up ⟨hu1, hu.2⟩)
    · refine disjoint_left.1 hd ⟨r, ⟨hr1, hr.2⟩, rfl⟩ ⟨u, ⟨hu1, hu.2⟩, ?_⟩
      rw [← ha.pos u ⟨hu1, hu.2⟩, ← hb.pos r ⟨hr1, (hr.2.trans ht.2).le⟩, h]

theorem gate_arrive (hside : 0 < e.sign * (y - x)) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁)
    (hst : a.pos s = b.pos t) (hd : Disjoint (b.pos '' Ioo t₀ t) (a.pos '' Ioc s₀ s₁)) :
    Arrive (v.pos ∘ τ) (w.pos ∘ σ) s₀ s t₀ t e := by
  have hva := ha.view hv
  have hvb := hb.view hw
  have h1 : Icc s₀ s ⊆ Icc s₀ s₁ := Icc_subset_Icc le_rfl hs.2.le
  have h2 : Icc t₀ t ⊆ Icc t₀ t₁ := Icc_subset_Icc le_rfl ht.2.le
  have hxy : x ≠ y := by rintro rfl; simp at hside
  have hc := (contact_iff hφ ha hb hs ht).1 hst
  refine ⟨hs.1, ht.1, hva.cont.mono h1, hvb.cont.mono h2, hc, fun u hu r hr h => ?_,
    fun u hu => hv.2.2 _ (ha.maps' (h1 hu)), fun u hu => hw.2.2 _ (hb.maps' (h2 hu)), hva.real, hvb.real, ?_⟩
  · have h3 : r = t := by
      by_contra h4
      exact gate_miss ha hb hv hw hxy ht hd u (h1 hu) r ⟨hr.1, lt_of_le_of_ne hr.2 h4⟩ h
    subst h3
    exact ⟨hva.inj (h1 hu) (Ioo_subset_Icc_self hs) (h.trans hc.symm), rfl⟩
  · show 0 < e.sign * ((w.pos (σ t₀)).re - (v.pos (τ s₀)).re)
    rw [ha.zero, hb.zero, hv.2.1, hw.2.1]; simpa using hside

end Pair

/-- **The reference outcome at the contact.** -/
theorem ref_of_cut {g : GatePair} {H' : HField} (hT : H' ∈ tests k g) (hφ : IsChart C.map C.turn)
    (ha : Lead k C a (g.first k H') τ s₀ s₁ m) (hb : Lead k C b (g.second k H') σ t₀ t₁ n)
    (hside : 0 < e.sign * (g.y - g.x)) (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁) (hst : a.pos s = b.pos t)
    (hd : Disjoint (b.pos '' Ioo t₀ t) (a.pos '' Ioc s₀ s₁)) {f : Flattening} (hf : f.straight a s)
    (hfs : ∀ᶠ r in 𝓝[<] t, 0 < f.height e b r) :
    Ref k ((g.first k H').pos ∘ τ) ((g.second k H').pos ∘ σ) s s₁ t t₁ e (e.sign * g.height k) := by
  obtain ⟨hG, Γ, Δ, ζ, ξ, ρ, ρ', ra, rb, hR⟩ := hT
  have hv := hG.line₁
  have hw := hG.line₂
  have hxy : g.x ≠ g.y := fun h => by rw [h] at hside; simp at hside
  have hs' := Ioo_subset_Icc_self hs
  have ht' := Ioo_subset_Icc_self ht
  have ma : MapsTo τ (Icc s₀ s₁) (Ico 0 1) := fun r hr => ha.maps' hr
  have mb : MapsTo σ (Icc t₀ t₁) (Ico 0 1) := fun r hr => hb.maps' hr
  have la : s₁ ∈ Icc s₀ s₁ := ⟨ha.lt.le, le_rfl⟩
  have lb : t₁ ∈ Icc t₀ t₁ := ⟨hb.lt.le, le_rfl⟩
  -- the clocks of the two paths
  obtain ⟨σa, τa, ca, ea⟩ := clock_of (α := (g.first k H').pos ∘ τ) (β := realTime Γ)
    (σ := fun r => (ρ (τ r) : ℝ)) (NNReal.continuous_coe.comp_continuousOn (ra.cont.comp ha.cont ma))
    (fun p hp q hq hpq => NNReal.coe_lt_coe.2 (ra.mono (ma hp) (ma hq) (ha.mono hp hq hpq))) ha.lt.le
    (fun r hr => by rw [realTime_coe, ← ra.pos _ (ma hr)]; rfl)
  obtain ⟨σb, τb, cb, eb⟩ := clock_of (α := (g.second k H').pos ∘ σ) (β := realTime Δ)
    (σ := fun r => (ρ' (σ r) : ℝ)) (NNReal.continuous_coe.comp_continuousOn (rb.cont.comp hb.cont mb))
    (fun p hp q hq hpq => NNReal.coe_lt_coe.2 (rb.mono (mb hp) (mb hq) (hb.mono hp hq hpq))) hb.lt.le
    (fun r hr => by rw [realTime_coe, ← rb.pos _ (mb hr)]; rfl)
  have qa : σa s = ρ (τ s) := ea hs'
  have qb : σb t = ρ' (σ t) := eb ht'
  have hc := (contact_iff hφ ha hb hs ht).1 hst
  have hcon : IsInteriorAvailableContact Δ ξ Γ ζ (ρ' (σ t)) (ρ (τ s)) := by
    refine ⟨rb.lt _ (mb ht'), ra.lt _ (ma hs'), ?_, ?_⟩
    · rw [← ra.pos _ (ma hs'), ← rb.pos _ (mb ht'), hc]
    · rw [← rb.pos _ (mb ht')]; exact hb.up (Ioo_subset_Ioc_self ht)
  have hmiss : ∃ T > ρ (τ s), ∀ s' < ρ' (σ t), ∀ t' ≤ T, Δ s' ≠ Γ t' := by
    refine ⟨ρ (τ s₁), ra.mono (ma hs') (ma la) (ha.mono hs' la hs.2), fun s' hs2 t' ht2 h => ?_⟩
    obtain ⟨r, hr, rfl⟩ := rb.surj s' ((ENNReal.coe_lt_coe.2 hs2).trans (rb.lt _ (mb ht')))
    obtain ⟨u, hu, rfl⟩ := ra.surj t' ((ENNReal.coe_le_coe.2 ht2).trans_lt (ra.lt _ (ma la)))
    have h1 : r < σ t := (rb.mono.lt_iff_lt hr (mb ht')).1 hs2
    have h2 : u ≤ τ s₁ := (ra.mono.le_iff_le hu (ma la)).1 ht2
    obtain ⟨r', hr', rfl⟩ := intermediate_value_Icc ht.1.le (hb.cont.mono (Icc_subset_Icc le_rfl ht.2.le))
      (show r ∈ Icc (σ t₀) (σ t) by rw [hb.zero]; exact ⟨hr.1, h1.le⟩)
    obtain ⟨u', hu', rfl⟩ := intermediate_value_Icc ha.lt.le ha.cont
      (show u ∈ Icc (τ s₀) (τ s₁) by rw [ha.zero]; exact ⟨hu.1, h2⟩)
    refine gate_miss ha hb hv hw hxy ht hd u' hu' r' ⟨hr'.1, lt_of_le_of_ne hr'.2 ?_⟩ ?_
    · rintro rfl; exact lt_irrefl _ h1
    · rw [ra.pos _ hu, rb.pos _ hr, h]
  rcases hR e hside _ _ hcon hmiss with h1 | h1
  · refine Ref.clock ca cb hs ht ?_
    rw [qa, qb]
    exact h1 _ (NNReal.coe_lt_coe.2 (ra.mono (ma hs') (ma la) (ha.mono hs' la hs.2))) _
      (NNReal.coe_lt_coe.2 (rb.mono (mb ht') (mb lb) (hb.mono ht' lb ht.2)))
  · exfalso
    obtain ⟨F, hF⟩ := exists_straight (gate_paired hφ ha hb hv hw hs ht hst).1
    obtain ⟨d₀, hd₀, h2⟩ := ha.straight (gate_paired hφ ha hb hv hw hs ht hst).1 hs hF
    obtain ⟨-, h3⟩ := h2 d₀ hd₀ le_rfl
    have hs2 := ca.mem hs
    have ht2 := cb.mem ht
    obtain ⟨d, h4⟩ := clock_straight ca.symm hs2 (p := σa s) (F := F.F) (d := d₀) (by rwa [ca.l s hs'])
    rw [qa] at h4
    refine h1 F d hF.1 h4 ?_
    have h5 := ((sides hφ ha hb hv hw hs ht hst hF hf).filter_mono nhdsWithin_le_nhds).and hfs
    have h6 := clock_left cb.symm ht2
    rw [cb.l t ht'] at h6
    rw [← qb]
    filter_upwards [h6.eventually h5, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht2.1 ht2.2)] with r h7 h8
    have h9 := (h7.1 e).2 h7.2
    rw [← cb.symm.eq r h8]
    exact h9

/-- **The rule at a first contact of two cut passages.** -/
theorem rule_of_cut {k : ℝ} (hk : flowing k) (hE : LateGap k) : ∃ T : GatePair → Set HField, Typical k T ∧
    ∀ {O : Window} (h : Fld O) (a b : Passage) (s₀ s₁ t₀ t₁ s t : ℝ), (∀ e, Cut k T h a b e s₀ s₁ t₀ t₁) →
      IsPath a → IsPath b → s ∈ Ioo s₀ s₁ → t ∈ Ioo t₀ t₁ → a.pos s = b.pos t →
      Disjoint (b.pos '' Ioo t₀ t) (a.pos '' Ioc s₀ s₁) → a.rule b k s t := by
  refine ⟨tests k, typical_tests hk hE, fun {O} h a b s₀ s₁ t₀ t₁ s t W pa pb hs ht hst hd => ?_⟩
  refine rule_of_verdict ⟨pa.arc s ?_, pb.arc t ?_, hst⟩ ⟨min (s - s₀) (s₁ - s) / 2, ?_, ?_⟩ fun e f hf hfs => ?_
  · obtain ⟨g, H', C, τ, σ, m, n, -, -, -, -, -, -, la, -⟩ := W .left
    exact la.sub (Ioo_subset_Ioc_self hs)
  · obtain ⟨g, H', C, τ, σ, m, n, -, -, -, -, -, -, -, lb⟩ := W .left
    exact lb.sub (Ioo_subset_Ioc_self ht)
  · exact half_pos (lt_min (by linarith [hs.1]) (by linarith [hs.2]))
  · filter_upwards [Ioo_mem_nhdsLT ht.1] with r hr hr'
    refine disjoint_left.1 hd ⟨r, hr, rfl⟩ (image_mono (fun z hz => ?_) hr')
    have m1 := min_le_left (s - s₀) (s₁ - s)
    have m2 := min_le_right (s - s₀) (s₁ - s)
    exact ⟨by linarith [hz.1, hs.1], by linarith [hz.2, hs.2]⟩
  · obtain ⟨g, H', C, τ, σ, m, n, hg, hside, hT, hC, hφ, -, la, lb⟩ := W e
    have hv := hT.1.line₁
    have hw := hT.1.line₂
    have hoff : b.offset - a.offset + ((n - m : ℤ) : ℝ) * period k = g.height k := by
      rw [gate_offset g k H', ← la.off, ← lb.off]; push_cast; ring
    have hR := ref_of_cut hT hφ la lb hside hs ht hst hd hf hfs
    rw [← hoff] at hR
    exact ⟨_, verdict_back hφ la lb hv hw pa pb hs ht hst (verdict_of_ref hφ (clip_view la hv) (clip_view lb hw)
      hs ht (clip_tidy la hv hφ) (clip_tidy lb hw hφ) (gate_arrive hφ la lb hv hw hside hs ht hst hd)
      (a := clip a (g.first k H') τ C m s₀ s₁) (b := clip b (g.second k H') σ C n t₀ t₁) hf hfs hR)⟩

end IGBlueprint.Lib.N27_3K5
