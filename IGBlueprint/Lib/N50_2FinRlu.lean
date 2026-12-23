import IGBlueprint.Lib.N50_2FinTrn
import IGBlueprint.Lib.N48_4FinRea

/-!
# Node 50.2: one realization, seen from a label `u`

`Rlu`: the realization `Rlz` of node 48.4 at a label `u` in place of the origin; the contour with its origin at `u` is `trc c u`. The proofs are
those of node 48.4. `seq_at`: of two lenses the outer one is visited first. `Rlu.exists_in`, `Rlu.disj`, `Rlu.between`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N32_3Fin (past_eq tr_closure)
open IGBlueprint.Lib.N36_2Fin (vis Lev rm)
open IGBlueprint.Lib.N28_4Fin (Nice)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl Gap Cell.free
open InteractingSLE.WangWu (jordanIn jordanOut)

local notation "I" => unitInterval

/-- **One realization**, seen from the label `u`. -/
structure Rlu (k : ℝ) (e e' : ℂ → PlaneRay) (D : Set ℂ) (c : Contour) (u : ℂ) (A P : Passage) (i : Inward) (x : PlaneRay) : Prop where
  W : World k e e' D
  dy : Dense D
  F : Full e e' D c c.through
  hv : u ∈ D
  hA : A.pos = line (e u) 0
  hP : ∃ j, P.pos = line (e' u) j
  le : Below A.pos P.pos
  next : Below P.pos (deck 1 ∘ A.pos)
  inj : InjOn Complex.exp (A.gapRegion P)
  lev : Lev (trc c u) 0 i
  dom : i.I = Iio ((trc c u).through 0)
  eta : ∀ t ∈ i.I, i.η t = (trc c u).η t
  proj : ∀ t, i.increasingAt t → invert (pt (i.η t)) = pt (x.η (i.A t))
  conv : Blk.Conv (trc c u)
  gen : x.generated
  tp : TipProps x


variable {c : Contour} {u : ℂ} {f f' : SphereMap} {C C' : Set ℂ} {a a' b b' : Curve} {θ θ' : I → ℝ} {Q Q' : ℝ → ℝ} {l : Inward}
  {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {d : ℤ} {A P : Passage} {s₀ s₁ t₀ t₁ s₀' s₁' t₀' t₁' : ℝ}

/-- **Of two lenses the outer one is visited first.** -/
theorem seq_at (W : World k e e' S) (hS : Dense S) (F : Full e e' S c c.through) (hv : u ∈ S) (hd : Alt (e u) (e' u) d) (H : Str A P)
    (ha : A.pos = line (e u) 0) (hc : P.pos = line (e' u) (0 + 1 - d)) (Z : Cell A.pos P.pos s₀ s₁ t₀ t₁)
    (Z' : Cell A.pos P.pos s₀' s₁' t₀' t₁') (hs : s₁ ≤ s₀') (hbd : Bornology.IsBounded (pk ⁻¹' jordanIn (loop A.pos P.pos s₀' s₁' t₀' t₁')))
    (hdis : Disjoint (img (jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁))) (img (jordanIn (loop A.pos P.pos s₀' s₁' t₀' t₁'))))
    (B : Blk (trc c u) f (img (jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁))) a θ)
    (B' : Blk (trc c u) f' (img (jordanIn (loop A.pos P.pos s₀' s₁' t₀' t₁'))) a' θ') (K' : Cho a' b' Q') (D' : Door (trc c u) f' θ')
    (hL : Lev (trc c u) 0 l) (hu : Blk.Conv (trc c u)) : θ' 1 ≤ θ 0 := by
  have hcη : Continuous c.η := F.area.1.1
  have hcη' : Continuous (trc c u).η := hcη.sub continuous_const
  refine (B.sep B' hcη' hdis).resolve_left fun h => ?_
  set J := jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁)
  set J' := jordanIn (loop A.pos P.pos s₀' s₁' t₀' t₁') with hJ'
  have hj := H.jor Z
  have hj' := H.jor Z'
  -- a point of the inner lens
  obtain ⟨q, hqC, hqS⟩ : ((fun z => z - u) ⁻¹' img J ∩ S).Nonempty := by
    refine hS.inter_open_nonempty _ (B.opn.preimage (continuous_id.sub continuous_const)) ?_
    obtain ⟨z, hz⟩ : (pt '' img J).Nonempty := ⟨_, B.unif.2.2.1.mapsTo (show pt Complex.I ∈ half from ⟨Complex.I, show (0:ℝ) < Complex.I.im by simp, rfl⟩)⟩
    obtain ⟨w, hw, -⟩ := hz
    exact ⟨w + u, by show w + u - u ∈ img J; rwa [add_sub_cancel_right]⟩
  obtain ⟨α, hα, hαq⟩ := hqC
  have hαq : Complex.exp α = q - u := hαq
  have hq0 : q ≠ u := fun h => Complex.exp_ne_zero α (by rw [hαq, h, sub_self])
  obtain ⟨d', hd'⟩ := W.alt q hqS
  -- its time
  have hTq : c.through q ≤ θ' 0 := by
    obtain ⟨p, hp, ep⟩ := B.unif.2.2.1.surjOn (show pt (q - u) ∈ pt '' img J from ⟨q - u, ⟨α, hα, hαq⟩, rfl⟩)
    have hpr : p ∈ a.trace := B.trace ▸ subset_closure hp
    obtain ⟨r, hr, rfl⟩ := hpr
    have h1 : c.η (θ ⟨r, hr⟩) = q := by
      have : c.η (θ ⟨r, hr⟩) - u = q - u := OnePoint.coe_injective ((B.eq ⟨r, hr⟩).symm.trans ep)
      linear_combination this
    rw [← F.once q hqS _ h1]
    exact (B.mono.monotone (show (⟨r, hr⟩ : I) ≤ 1 from hr.2)).trans h
  have hrays : tr (pth e q) q ∪ tr (pth e' q) q ⊆ c.η '' Iic (θ' 0) := by
    refine (tr_closure W hqS hd').trans (inter_subset_left.trans ?_)
    rw [← past_eq W hS F hqS hd']
    exact image_mono (Iic_subset_Iic.2 hTq)
  have hTc : IsClosed (c.η '' Iic (θ' 0)) := N34_5Fin.Rea.past_closed F.area _
  obtain ⟨g1, g2⟩ := both_sides W hqS hv hq0 hd H ha hc Z Z' hs (T := c.η '' Iic (θ' 0))
    (fun r => hrays (.inl (.inr (mem_range_self r)))) (fun r => hrays (.inr (.inr (mem_range_self r))))
    (fun w hw ⟨t, ht, et⟩ => B'.past_off ⟨w, hw, rfl⟩ ⟨t, ht, by show c.η t - u = _; rw [et, add_sub_cancel_right]⟩) hα (by rw [hαq, sub_add_cancel])
  refine B'.not_shut K' D' hL hu fun p hp => ?_
  have hp1 : p ∉ img J' := fun h => by
    have := disjoint_frontier_iff_isOpen.2 B'.opn
    exact disjoint_left.1 this hp h
  have hcl : closure (img J') ⊆ Complex.exp '' closure (pk ⁻¹' J') :=
    closure_minimal (image_mono subset_closure) (hbd.isCompact_closure.image Complex.continuous_exp).isClosed
  obtain ⟨w, hw, rfl⟩ := hcl hp.1
  have hw1 : pk w ∈ frontier J' := by
    refine ⟨?_, fun h => hp1 ⟨w, (interior_subset h : pk w ∈ J'), rfl⟩⟩
    exact continuous_pk.closure_preimage_subset _ hw
  rw [hJ', InteractingSLE.WangWu.frontier_jordanIn hj'] at hw1
  have hT' : ∀ {w : ℂ}, w + u ∈ c.η '' Iic (θ' 0) → w ∈ (trc c u).η '' Iic (θ' 0) := fun {w} ⟨t, ht, et⟩ =>
    ⟨t, ht, by show c.η t - u = w; rw [et, add_sub_cancel_right]⟩
  have key : ∀ {g : ℝ → ℂ} {p₀ p₁ : ℝ}, Continuous g → 0 ≤ p₀ → p₀ < p₁ → p₁ ≤ 1 →
      (∀ y ∈ Ioo p₀ p₁, Complex.exp (g (lt y)) + u ∈ c.η '' Iic (θ' 0)) → ∀ y ∈ Icc p₀ p₁, lineArc g y = pk w →
      Complex.exp w ∈ (trc c u).η '' Iic (θ' 0) := by
    refine fun {g p₀ p₁} hg h0 h01 h1 hall y hy ey => hT' ?_
    have hyi : y ∈ Ioo (0:ℝ) 1 := mem_Ioo_of_Diam ⟨h0.trans hy.1, hy.2.trans h1⟩ (ey ▸ pk_mem w)
    rw [lineArc_mid hyi] at ey
    have hco : ContinuousAt (fun y => Complex.exp (g (lt y)) + u) y :=
      ((Complex.continuous_exp.comp hg).add continuous_const).continuousAt.comp (f := lt) (continuousOn_lt.continuousAt (Ioo_mem_nhds hyi.1 hyi.2))
    have h2 := (hco.continuousWithinAt (s := Ioo p₀ p₁)).mem_closure (by rw [closure_Ioo h01.ne]; exact hy)
      (t := c.η '' Iic (θ' 0)) hall
    rw [hTc.closure_eq] at h2
    rw [← pk_injective ey]; exact h2
  rcases hw1 with ⟨y, hy, ey⟩ | ⟨y, hy, ey⟩
  · exact key H.la.cont Z'.s0 Z'.slt Z'.s1 g1 y hy ey
  · exact key H.lc.cont Z'.t0 Z'.tlt Z'.t1 g2 y hy ey


namespace Rlu

variable {k : ℝ} {e e' : ℂ → PlaneRay} {D : Set ℂ} {c : Contour} {u : ℂ} {A P : Passage} {i : Inward} {x : PlaneRay} (H : Rlu k e e' D c u A P i x)
include H

theorem alt : ∃ d, Alt (e u) (e' u) d ∧ P.pos = line (e' u) (0 + 1 - d) := by
  obtain ⟨j, hj⟩ := H.hP
  have h1 := H.le
  have h2 := H.next
  rw [H.hA, hj] at h1
  rw [H.hA, hj] at h2
  exact ⟨1 - j, alt_of_below (H.W.nL u H.hv) (H.W.nR u H.hv) h1 h2, by rw [hj]; congr 1; ring⟩

theorem str : Str A P := by
  obtain ⟨j, hj⟩ := H.hP
  have nL := H.W.nL u H.hv
  have nR := H.W.nR u H.hv
  refine ⟨H.hA ▸ properLine nL 0, hj ▸ properLine nR j, H.le, H.next, ?_, ?_⟩
  · rw [H.hA, hj]
    exact fun p q huv h => H.W.sw.noRun H.hv H.hv _ (properLine nL 0).cont (prj_line nL 0 u) j p q huv h
  · rw [H.hA, hj]
    exact fun p q huv h => H.W.noRun H.hv H.hv _ (properLine nR j).cont (prj_line nR j u) 0 p q huv h

/-- Each level has a time at which the ray is read. -/
theorem read (s : ℝ) : ∃ t < (trc c u).through 0, i.A t = s ∧ invert (pt ((trc c u).η t)) = pt (x.η s) := by
  set T := (trc c u).through 0 with hT
  obtain ⟨t₁, h1, e1⟩ := H.lev.onto s
  obtain ⟨t₀, h0, e0⟩ := H.lev.onto (s - 1)
  have hcont : ContinuousOn i.A (Icc t₀ t₁) := H.lev.cont.mono fun t ht => ht.2.trans_lt h1
  have h01 : t₀ ≤ t₁ := by
    by_contra hn
    have := H.lev.mono (mem_Iio.2 h1) (mem_Iio.2 h0) (not_le.1 hn).le
    rw [e0, e1] at this; linarith
  set K : Set ℝ := Icc t₀ t₁ ∩ i.A ⁻¹' {s} with hK
  have hKc : IsCompact K := isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t, ht, hmin⟩ := hKc.exists_isLeast ⟨t₁, ⟨h01, le_rfl⟩, e1⟩
  have htT : t < T := ht.1.2.trans_lt h1
  have hA : i.A t = s := ht.2
  have hinc : i.increasingAt t := by
    refine ⟨H.dom ▸ htT, ?_⟩
    rintro ⟨w, hu, v, hv, hut, htv, h⟩
    rw [H.dom] at hu hv
    have h2 : i.A w = s := le_antisymm (hA ▸ H.lev.mono hu (mem_Iio.2 htT) hut.le) (by
      rw [h, ← hA]; exact H.lev.mono (mem_Iio.2 htT) hv htv.le)
    have h3 : t₀ ≤ w := by
      by_contra hn
      have := H.lev.mono hu (mem_Iio.2 h0) (not_le.1 hn).le
      rw [e0, h2] at this; linarith
    exact absurd (hmin ⟨⟨h3, hut.le.trans ht.1.2⟩, h2⟩) (not_le.2 hut)
  refine ⟨t, htT, hA, ?_⟩
  rw [← H.eta t (H.dom ▸ htT), H.proj t hinc, hA]

theorem ne (s : ℝ) : x.η s ≠ 0 := fun h => by
  obtain ⟨t, -, -, h1⟩ := H.read s
  rw [h] at h1
  by_cases h2 : (trc c u).η t = 0
  · have h3 : invert (pt ((trc c u).η t)) = pole := by
      show (if (trc c u).η t = 0 then pole else pt ((trc c u).η t)⁻¹) = _
      rw [ite_eq_left h2]
    rw [h3] at h1
    exact OnePoint.infty_ne_coe _ h1
  · have h3 : invert (pt ((trc c u).η t)) = pt ((trc c u).η t)⁻¹ := by
      show (if (trc c u).η t = 0 then pole else pt ((trc c u).η t)⁻¹) = _
      rw [ite_eq_right h2]
    rw [h3] at h1
    exact inv_ne_zero h2 (OnePoint.coe_injective h1)

theorem exp_tip (s : ℝ) : Complex.exp (x.tipLog s) = x.η s := exp_tipLog ((H.gen s).2.2.2 s le_rfl).2.1 (H.ne s)

theorem lift_cont : Continuous x.tipLog := continuous_tipLog H.gen H.ne

theorem re_tip : Complex.re ∘ x.tipLog = fun t => Real.log ‖x.η t‖ := by
  funext t
  rw [← H.exp_tip t, Complex.norm_exp, Real.log_exp]; rfl

theorem lift_bot : Tendsto (Complex.re ∘ x.tipLog) atBot atBot := by
  rw [H.re_tip]
  refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => norm_pos_iff.2 (H.ne t)⟩)
  have := H.tp.zero.norm
  rwa [norm_zero] at this

theorem lift_top : Tendsto (Complex.re ∘ x.tipLog) atTop atTop := by
  rw [H.re_tip]
  exact Real.tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop.comp H.tp.infty)


variable {T : Set Lens} {l l' : Lens}

/-- **The contour enters a lens in each time interval.** -/
theorem exists_in (all : ∀ l : Lens, l.incident A P → ∃ l' ∈ T, points l'.dom = points l.dom) {t₁ t₂ : ℝ} (h : t₁ < t₂) (h2 : t₂ ≤ (trc c u).through 0) :
    ∃ l ∈ T, ∃ r ∈ Ioo t₁ t₂, (trc c u).η r ∈ Complex.exp '' points l.dom := by
  obtain ⟨d, hd, hP⟩ := H.alt
  obtain ⟨_, ⟨q, hq, rfl⟩, h3⟩ := H.F.thru.dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h)
  have h4 : Lt e q u := (H.F.thru.lt q hq u H.hv).2 (h3.2.trans_le (trc_through c u ▸ h2))
  obtain ⟨a, ha, ea⟩ := lf_of_lt H.W hq H.hv hd h4
  have hs := H.str
  have ha' : a ∈ A.gapRegion P := by
    show a ∈ upSet A.pos ∩ downSet P.pos
    rw [H.hA, hP]; exact ha
  obtain ⟨l, h5, h6⟩ := N40_4Fin.exists_incident hs.la hs.lc hs.h1 hs.h2 ha'
  obtain ⟨l', h7, h8⟩ := all l h5
  refine ⟨l', h7, _, h3, ?_⟩
  show c.η (c.through q) - u ∈ _
  rw [H.F.thru.val q hq, h8, ← ea]
  exact ⟨a, h6 ▸ mem_connectedComponentIn ha', by simp⟩

/-- Two lenses are disjoint after the exponential map. -/
theorem disj (inc : ∀ l ∈ T, l.incident A P) (one : ∀ l ∈ T, ∀ l' ∈ T, points l.dom = points l'.dom → l = l') (hl : l ∈ T) (hl' : l' ∈ T) (h : l ≠ l') :
    Disjoint (Complex.exp '' points l.dom) (Complex.exp '' points l'.dom) := by
  have hG : ∀ l ∈ T, points l.dom ⊆ A.gapRegion P := fun l hl => by
    obtain ⟨z, -, e⟩ := (inc l hl).2.1
    rw [e]; exact connectedComponentIn_subset _ _
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  have h1 := H.inj (hG l' hl' hw) (hG l hl hz) e
  subst h1
  refine h (one l hl l' hl' ?_)
  obtain ⟨z, -, e⟩ := (inc l hl).2.1
  obtain ⟨z', -, e'⟩ := (inc l' hl').2.1
  rw [e] at hz ⊢
  rw [e'] at hw ⊢
  rw [connectedComponentIn_eq hz, connectedComponentIn_eq hw]

/-- The last time at a level and the first time at a later level. -/
theorem between {s t : ℝ} (hst : s < t) : ∃ t₁ t₂, t₁ < t₂ ∧ t₂ < (trc c u).through 0 ∧ ∀ r ∈ Ioo t₁ t₂, i.A r ∈ Ioo s t := by
  obtain ⟨a, ha, ea⟩ := H.lev.onto s
  obtain ⟨b, hb, eb⟩ := H.lev.onto t
  have hab : a < b := by
    by_contra hn
    have := H.lev.mono (mem_Iio.2 hb) (mem_Iio.2 ha) (not_lt.1 hn)
    rw [ea, eb] at this; linarith
  have hc : ContinuousOn i.A (Icc a b) := H.lev.cont.mono fun r hr => hr.2.trans_lt hb
  have hK : ∀ y, IsCompact (Icc a b ∩ i.A ⁻¹' {y}) := fun y =>
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t₁, h1, h1'⟩ := (hK s).exists_isGreatest ⟨a, ⟨le_rfl, hab.le⟩, ea⟩
  obtain ⟨t₂, h2, h2'⟩ := (hK t).exists_isLeast ⟨b, ⟨hab.le, le_rfl⟩, eb⟩
  have m1 : t₁ < (trc c u).through 0 := h1.1.2.trans_lt hb
  have m2 : t₂ < (trc c u).through 0 := h2.1.2.trans_lt hb
  have e1 : i.A t₁ = s := h1.2
  have e2 : i.A t₂ = t := h2.2
  have h12 : t₁ < t₂ := by
    by_contra hn
    have := H.lev.mono (mem_Iio.2 m2) (mem_Iio.2 m1) (not_lt.1 hn)
    rw [e1, e2] at this; linarith
  refine ⟨t₁, t₂, h12, m2, fun r hr => ⟨?_, ?_⟩⟩
  · refine lt_of_le_of_ne (e1 ▸ H.lev.mono (mem_Iio.2 m1) (mem_Iio.2 (hr.2.trans m2)) hr.1.le) fun h => ?_
    exact absurd (h1' ⟨⟨h1.1.1.trans hr.1.le, hr.2.le.trans h2.1.2⟩, h.symm⟩) (not_le.2 hr.1)
  · refine lt_of_le_of_ne (e2 ▸ H.lev.mono (mem_Iio.2 (hr.2.trans m2)) (mem_Iio.2 m2) hr.2.le) fun h => ?_
    exact absurd (h2' ⟨⟨h1.1.1.trans hr.1.le, hr.2.le.trans h2.1.2⟩, h⟩) (not_le.2 hr.2)


end Rlu

end IGBlueprint.Lib.N50_2Fin
