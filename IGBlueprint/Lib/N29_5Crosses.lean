import IGBlueprint.Lib.N29_5Cells

/-! # Node 29.5: the middle line crosses every incident lens. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Bornology
open IGBlueprint.Lib.N29_1
open LQGMetric.JordanMap (IsJordanCurve)

namespace IGBlueprint.Lib.N29_5

variable {a b c : Passage}

theorem logit_lt_logit {r m : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hm : m ∈ Ioo (0 : ℝ) 1) (h : r < m) :
    logit r < logit m := by
  have e1 := logistic_logit hr
  have e2 := logistic_logit hm
  exact strictMono_logistic.lt_iff_lt.1 (by rw [e1, e2]; exact h)

/-- The cut at a finite pin of the walls, in the packed plane. -/
theorem packed_cut (hs : StripData a b c) {v u : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (hpin : phi a.pos v = phi c.pos u) :
    ∃ V W : Set ℂ, IsOpen V ∧ IsOpen W ∧ Disjoint V W ∧
      dia '' upSet a.pos ∩ dia '' downSet c.pos ⊆ V ∪ W ∧
      ∀ f ∈ ({a.pos, b.pos, c.pos} : Set (ℝ → ℂ)), ∀ r ∈ Icc (0 : ℝ) 1,
        phi f r = phi a.pos v →
        (∀ m ∈ Ioo 0 r, phi f m ∈ V) ∧ (∀ m ∈ Ioo r 1, phi f m ∈ W) := by
  set z := a.pos (logit v) with hz
  have hav : phi a.pos v = dia z := phi_of_mem _ hv
  have hzc : z ∈ range c.pos := by
    have h1 : phi c.pos u = dia z := hpin.symm.trans hav
    have hu' := mem_Ioo_of_diamond c.pos hu (h1 ▸ dia_mem z)
    rw [phi_of_mem _ hu'] at h1
    exact ⟨_, dia_injective h1⟩
  obtain ⟨V, W, hV, hW, hVW, hcov, hcut⟩ := exists_pin_cut hs (mem_range_self _) hzc
  refine ⟨dia '' V, dia '' W, isOpen_image_dia hV, isOpen_image_dia hW,
    (disjoint_image_iff dia_injective).2 hVW, ?_, fun f hf r hr e => ?_⟩
  · rw [← image_inter dia_injective, ← image_union]
    exact image_mono hcov
  obtain ⟨hfl, hfd, hfu⟩ := strip_lines hs f hf
  rw [hav] at e
  have hr' := mem_Ioo_of_diamond f hr (e ▸ dia_mem z)
  rw [phi_of_mem _ hr'] at e
  obtain ⟨hlo, hhi⟩ := hcut f hfl hfd hfu (logit r) (dia_injective e)
  constructor
  · intro m hm
    have hm' : m ∈ Ioo (0 : ℝ) 1 := ⟨hm.1, hm.2.trans hr'.2⟩
    rw [phi_of_mem _ hm']
    exact mem_image_of_mem _ (hlo _ (logit_lt_logit hm' hr' hm.2))
  · intro m hm
    have hm' : m ∈ Ioo (0 : ℝ) 1 := ⟨hr'.1.trans hm.1, hm.2⟩
    rw [phi_of_mem _ hm']
    exact mem_image_of_mem _ (hhi _ (logit_lt_logit hr' hm' hm.1))

theorem line_of_mem (hs : StripData a b c) {f : ℝ → ℂ}
    (hf : f ∈ ({a.pos, b.pos, c.pos} : Set (ℝ → ℂ))) : ProperLine f := (strip_lines hs f hf).1

/-- After a common pin on one line means after it on any other line. -/
theorem order_lo (hs : StripData a b c) {f g : ℝ → ℂ}
    (hf : f ∈ ({a.pos, b.pos, c.pos} : Set (ℝ → ℂ)))
    (hg : g ∈ ({a.pos, b.pos, c.pos} : Set (ℝ → ℂ)))
    {v u r s w m : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hv1 : v < 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hpin : phi a.pos v = phi c.pos u) (hr : r ∈ Icc (0 : ℝ) 1) (hs' : s ∈ Icc (0 : ℝ) 1)
    (hw : w ∈ Icc (0 : ℝ) 1) (hm : m ∈ Icc (0 : ℝ) 1) (e1 : phi f r = phi a.pos v)
    (e2 : phi g s = phi a.pos v) (e3 : phi g m = phi f w) (hrw : r < w) : s ≤ m := by
  have hfl := line_of_mem hs hf
  have hgl := line_of_mem hs hg
  rcases hs'.1.eq_or_lt with h | hs0
  · exact h ▸ hm.1
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hv0 : 0 < v := by
    refine lt_of_le_of_ne hv.1 fun h => hs0.ne' ?_
    exact injOn_phi hgl hs' h0 (by rw [e2, ← h, phi_zero, phi_zero])
  obtain ⟨V, W, -, -, hVW, -, hcut⟩ := packed_cut hs ⟨hv0, hv1⟩ hu hpin
  rcases hw.2.eq_or_lt with h | hw1
  · have : m = 1 := injOn_phi hgl hm h1 (by rw [e3, h, phi_one, phi_one])
    exact this ▸ hs'.2
  by_contra hlt
  have hW := (hcut f hf r hr e1).2 w ⟨hrw, hw1⟩
  rcases hm.1.eq_or_lt with h | hm0
  · have : w = 0 := injOn_phi hfl hw h0 (by rw [← e3, ← h, phi_zero, phi_zero])
    exact (this ▸ hrw).not_ge hr.1
  have hV := (hcut g hg s hs' e2).1 m ⟨hm0, not_le.1 hlt⟩
  exact hVW.le_bot ⟨hV, e3 ▸ hW⟩

theorem order_hi (hs : StripData a b c) {f g : ℝ → ℂ}
    (hf : f ∈ ({a.pos, b.pos, c.pos} : Set (ℝ → ℂ)))
    (hg : g ∈ ({a.pos, b.pos, c.pos} : Set (ℝ → ℂ)))
    {v u r s w m : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hv0 : 0 < v) (hu : u ∈ Icc (0 : ℝ) 1)
    (hpin : phi a.pos v = phi c.pos u) (hr : r ∈ Icc (0 : ℝ) 1) (hs' : s ∈ Icc (0 : ℝ) 1)
    (hw : w ∈ Icc (0 : ℝ) 1) (hm : m ∈ Icc (0 : ℝ) 1) (e1 : phi f r = phi a.pos v)
    (e2 : phi g s = phi a.pos v) (e3 : phi g m = phi f w) (hrw : w < r) : m ≤ s := by
  have hfl := line_of_mem hs hf
  have hgl := line_of_mem hs hg
  rcases hs'.2.eq_or_lt with h | hs1
  · exact h ▸ hm.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hv1 : v < 1 := by
    refine lt_of_le_of_ne hv.2 fun h => hs1.ne ?_
    exact injOn_phi hgl hs' h1 (by rw [e2, h, phi_one, phi_one])
  obtain ⟨V, W, -, -, hVW, -, hcut⟩ := packed_cut hs ⟨hv0, hv1⟩ hu hpin
  rcases hw.1.eq_or_lt with h | hw0
  · have : m = 0 := injOn_phi hgl hm h0 (by rw [e3, ← h, phi_zero, phi_zero])
    exact this ▸ hs'.1
  by_contra hlt
  have hV := (hcut f hf r hr e1).1 w ⟨hw0, hrw⟩
  rcases hm.2.eq_or_lt with h | hm1
  · have : w = 1 := injOn_phi hfl hw h1 (by rw [← e3, h, phi_one, phi_one])
    exact (this ▸ hrw).not_ge hr.2
  have hW := (hcut g hg s hs' e2).2 m ⟨not_le.1 hlt, hm1⟩
  exact hVW.le_bot ⟨e3 ▸ hV, hW⟩

/-- A nondegenerate arc of one packed line inside another one gives a shared projected piece. -/
theorem arc_shared {p q : Passage} (hp : p.line) (hq : q.line) {s t : ℝ} (hs : 0 < s)
    (hst : s < t) (ht : t < 1) (h : phi q.pos '' Icc s t ⊆ phi p.pos '' Icc 0 1) :
    (p.project 0).sharedAny (q.project 0) := by
  have hpl := properLine_of_line hp
  have hql := properLine_of_line hq
  set f : Icc (0 : ℝ) 1 → ℂ := fun x => phi p.pos x with hf
  have hfc : Continuous f := (continuous_phi hpl).comp continuous_subtype_val
  have hfi : Function.Injective f := fun x y e => Subtype.ext (injOn_phi hpl x.2 y.2 e)
  have hfe := hfc.isClosedEmbedding hfi
  set K := phi q.pos '' Icc s t with hK
  have hKc : IsCompact K := isCompact_Icc.image (continuous_phi hql)
  have hsub : K ⊆ range f := fun w hw => by
    obtain ⟨x, hx, e⟩ := h hw
    exact ⟨⟨x, hx⟩, e⟩
  have himg : f '' (f ⁻¹' K) = K := image_preimage_eq_of_subset hsub
  have hTp : IsPreconnected (f ⁻¹' K) := by
    refine hfe.isInducing.isPreconnected_image.1 ?_
    rw [himg]
    exact isPreconnected_Icc.image _ (continuous_phi hql).continuousOn
  have hTc : IsCompact (f ⁻¹' K) := (hKc.isClosed.preimage hfc).isCompact
  have hsK : phi q.pos s ∈ K := mem_image_of_mem _ ⟨le_rfl, hst.le⟩
  have htK : phi q.pos t ∈ K := mem_image_of_mem _ ⟨hst.le, le_rfl⟩
  obtain ⟨x, hx⟩ := hsub hsK
  obtain ⟨y, hy⟩ := hsub htK
  have hxy : (x : ℝ) ≠ y := fun e => by
    have h1 : phi q.pos s = phi q.pos t := by rw [← hx, ← hy, Subtype.ext e]
    have h2 := injOn_phi hql ⟨hs.le, (hst.trans ht).le⟩ ⟨(hs.trans hst).le, ht.le⟩ h1
    exact hst.ne h2
  set T : Set ℝ := Subtype.val '' (f ⁻¹' K) with hT
  have hxT : (x : ℝ) ∈ T := mem_image_of_mem _ (show f x ∈ K by rw [hx]; exact hsK)
  have hyT : (y : ℝ) ∈ T := mem_image_of_mem _ (show f y ∈ K by rw [hy]; exact htK)
  have hTconn : IsConnected T :=
    ⟨⟨_, hxT⟩, hTp.image _ continuous_subtype_val.continuousOn⟩
  have eT : T = Icc (sInf T) (sSup T) :=
    eq_Icc_of_connected_compact hTconn (hTc.image continuous_subtype_val)
  set α := sInf T with hα
  set β := sSup T with hβ
  have hαβ : α < β := by
    rw [eT] at hxT hyT
    rcases lt_or_gt_of_ne hxy with h' | h'
    · exact (hxT.1.trans_lt h').trans_le hyT.2
    · exact (hyT.1.trans_lt h').trans_le hxT.2
  have hmem : ∀ m ∈ Icc α β, m ∈ Icc (0 : ℝ) 1 ∧ phi p.pos m ∈ K := by
    intro m hm
    rw [← eT] at hm
    obtain ⟨z, hz, rfl⟩ := hm
    exact ⟨z.2, hz⟩
  have hint : ∀ m ∈ Icc α β, m ∈ Ioo (0 : ℝ) 1 ∧
      ∃ n ∈ Ioo (0 : ℝ) 1, phi p.pos m = phi q.pos n := by
    intro m hm
    obtain ⟨hm01, n, hn, e⟩ := hmem m hm
    have hn' : n ∈ Ioo (0 : ℝ) 1 := ⟨hs.trans_le hn.1, hn.2.trans_lt ht⟩
    exact ⟨mem_Ioo_of_diamond p.pos hm01 (e ▸ phi_diamond q.pos hn'), n, hn', e.symm⟩
  have hα' := (hint α ⟨le_rfl, hαβ.le⟩).1
  have hβ' := (hint β ⟨hαβ.le, le_rfl⟩).1
  refine sharedAny_of_closed_arc hpl hql hp.1 hq.1 (logit_lt_logit hα' hβ' hαβ) ?_
  rintro w ⟨τ, hτ, rfl⟩
  have hm : logistic τ ∈ Icc α β := by
    constructor
    · rw [← logistic_logit hα']
      exact strictMono_logistic.monotone hτ.1
    · rw [← logistic_logit hβ']
      exact strictMono_logistic.monotone hτ.2
  obtain ⟨-, n, hn, e⟩ := hint _ hm
  rw [phi_logistic, phi_of_mem _ hn] at e
  exact ⟨logit n, (dia_injective e).symm⟩

theorem cell_cut {u₁ u₂ v₁ v₂ : ℝ} (e : Exc a c u₁ u₂ v₁ v₂) (hs : StripData a b c) (ho : OrderedPins a b c)
    {V W : Set ℂ} (hV : IsOpen V) (hW : IsOpen W) (hVW : Disjoint V W)
    (hcov : dia '' upSet a.pos ∩ dia '' downSet c.pos ⊆ V ∪ W) {p : ℂ}
    (hp : p ∈ closure (cell a c u₁ u₂ v₁ v₂)) (hpW : p ∈ W) :
    cell a c u₁ u₂ v₁ v₂ ⊆ W ∧ Disjoint V (closure (cell a c u₁ u₂ v₁ v₂)) := by
  obtain ⟨y, hyW, hyD⟩ := mem_closure_iff.1 hp W hW hpW
  have h : cell a c u₁ u₂ v₁ v₂ ⊆ W :=
    (cell_props e hs ho).2.1.subset_left_of_subset_union hW hV hVW.symm
      (by rw [union_comm]; exact (cell_gap e hs ho).trans hcov) ⟨y, hyD, hyW⟩
  refine ⟨h, disjoint_left.2 fun w hwV hwc => ?_⟩
  obtain ⟨y, hyV, hyD⟩ := mem_closure_iff.1 hwc V hV hwV
  exact hVW.le_bot ⟨hyV, h hyD⟩

theorem cells_cross (hs : StripData a b c) (ho : OrderedPins a b c) :
    ∀ l : Lens, l.incident a c → l.crosses b.packedLine := by
  rintro l ⟨⟨hunif, hmaps, -, hbij, -⟩, hcomp, hpa, hpc, hwa, hwc⟩
  have ha := properLine_of_line hs.1
  have hb := properLine_of_line hs.2.1
  have hc := properLine_of_line hs.2.2.1
  obtain ⟨u₁, u₂, v₁, v₂, e, hU⟩ := exc_of_isComp hs ho hcomp
  have hvlt := e.vlt hs ho
  obtain ⟨hopen, -, hbound, -, -⟩ := cell_props e hs ho
  set D := cell a c u₁ u₂ v₁ v₂ with hD
  set J := loop a c u₁ u₂ v₁ v₂ with hJ
  have hroom : l.room = pt '' D := by
    change packed '' points l.dom = _
    rw [hU]
    exact packed_image e
  have hcl : closure D = D ∪ J := cell_closure e hs ho
  have hclroom : closure l.room = pt '' (D ∪ J) := by
    rw [hroom, (frontier_pt hopen hbound).1, hcl]
  -- the two vertices of the chart
  have himg : ∀ q ∈ l.room, ∃ z ∈ half, l.chart z = q := by
    intro q hq
    obtain ⟨w, hw, rfl⟩ := hq
    obtain ⟨z, hz, h⟩ := hunif.2.2.1.surjOn (show pt w ∈ onSphere l.dom from mem_image_of_mem _ hw)
    refine ⟨z, hz, ?_⟩
    obtain ⟨w', hw', h'⟩ := hmaps hz
    have h2 : unpack (l.chart z) = w := OnePoint.coe_injective h
    rw [← h', unpack_packed] at h2
    rw [← h', h2]
  have h0 : pt 0 ∈ closure half := by
    have h : (0 : ℂ) ∈ closure H := by
      refine Metric.mem_closure_iff.2 fun ε hε => ⟨((ε / 2 : ℝ) : ℂ) * I, ?_, ?_⟩
      · show 0 < (((ε / 2 : ℝ) : ℂ) * I).im
        simp [hε]
      · rw [dist_zero_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h)
  have hinf : pole ∈ closure half := by
    have h1 : Tendsto (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ) * I) atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have : (fun n : ℕ => ‖(((n : ℝ) + 1 : ℝ) : ℂ) * I‖) = fun n : ℕ => (n : ℝ) + 1 := by
        funext n
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [this]
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ => pt ((((n : ℝ) + 1 : ℝ) : ℂ) * I)) atTop (𝓝 pole) := by
      refine OnePoint.tendsto_coe_infty.comp ?_
      rwa [coclosedCompact_eq_cocompact]
    refine mem_closure_of_tendsto h2 (Eventually.of_forall fun n => mem_image_of_mem _ ?_)
    show 0 < ((((n : ℝ) + 1 : ℝ) : ℂ) * I).im
    simp
    positivity
  have h0n : pt 0 ∉ half := by
    rintro ⟨z, hz, h⟩
    have h1 : z = 0 := OnePoint.coe_injective h
    have h2 : 0 < z.im := hz
    rw [h1] at h2
    simp at h2
  have hinfn : pole ∉ half := OnePoint.infty_notMem_image_coe
  have hbdy : ∀ p ∈ closure half, p ∉ half → l.chart p ∈ pt '' J := by
    intro p hp hpn
    have h1 := hbij.mapsTo hp
    have h2 : l.chart p ∉ l.room := by
      intro h
      obtain ⟨z, hz, e'⟩ := himg _ h
      exact hpn (hbij.injOn (subset_closure hz) hp e' ▸ hz)
    rw [hclroom] at h1
    obtain ⟨w, hw | hw, e'⟩ := h1
    · exact absurd (hroom ▸ e' ▸ mem_image_of_mem pt hw) h2
    · exact ⟨w, hw, e'⟩
  set x : Sph := pt (phi a.pos v₁) with hx
  set y : Sph := pt (phi a.pos v₂) with hy
  have hxy : x ≠ y := fun h =>
    hvlt.ne (injOn_phi ha e.v1 e.v2 (OnePoint.coe_injective h))
  have pinned : ∀ q ∈ pt '' J, q ∈ a.packedLine.trace → q ∈ c.packedLine.trace →
      q = x ∨ q = y := by
    rintro q ⟨w, hw, rfl⟩ hqa hqc
    rw [trace_line a ha] at hqa
    rw [trace_line c hc] at hqc
    obtain ⟨_, ⟨s, hs', rfl⟩, es⟩ := hqa
    obtain ⟨_, ⟨r, hr, rfl⟩, er⟩ := hqc
    have es' := OnePoint.coe_injective es
    have er' := OnePoint.coe_injective er
    rcases hw with ⟨s0, hs0, rfl⟩ | ⟨r0, hr0, rfl⟩
    · have h1 : s = s0 := injOn_phi ha hs' ⟨e.v1.1.trans hs0.1, hs0.2.trans e.v2.2⟩ es'
      rcases hs0.1.eq_or_lt with h | h
      · exact Or.inl (by rw [← h])
      rcases hs0.2.eq_or_lt with h' | h'
      · exact Or.inr (by rw [h'])
      exact absurd ⟨r, hr, er'⟩ (e.mid_a hs ho ⟨h, h'⟩)
    · have h1 : r = r0 := injOn_phi hc hr ⟨e.u1.1.trans hr0.1, hr0.2.trans e.u2.2⟩ er'
      rcases hr0.1.eq_or_lt with h | h
      · exact Or.inl (by rw [← h, ← e.e1])
      rcases hr0.2.eq_or_lt with h' | h'
      · exact Or.inr (by rw [h', ← e.e2])
      exact absurd ⟨s, hs', es'⟩ (e.miss r0 ⟨h, h'⟩)
  have hent : l.entry = x ∨ l.entry = y :=
    pinned _ (hbdy _ h0 h0n) hpa.1 hpc.1
  have hext : l.exit = x ∨ l.exit = y :=
    pinned _ (hbdy _ hinf hinfn) hpa.2.1 hpc.2.1
  have hne : l.entry ≠ l.exit := fun h => by
    have := hbij.injOn h0 hinf h
    exact OnePoint.coe_ne_infty _ this
  have hends : l.entry = x ∧ l.exit = y := by
    rcases hent with h1 | h1 <;> rcases hext with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact ⟨h1, h2⟩
    · rw [h1, h2] at hpa
      exact absurd ((precedes_line a ha e.v2 e.v1).1 hpa) (not_le.2 hvlt)
    · exact absurd (h1.trans h2.symm) hne
  obtain ⟨hent', hext'⟩ := hends
  -- the middle line passes through the two pins in the same order
  have hpin : ∀ {s u : ℝ}, s ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 → phi a.pos s = phi c.pos u →
      pt (phi a.pos s) ∈ Pins a c := by
    intro s u hs' hu h
    refine ⟨?_, ?_⟩
    · rw [trace_line a ha]
      exact mem_image_of_mem _ (mem_image_of_mem _ hs')
    · rw [trace_line c hc, h]
      exact mem_image_of_mem _ (mem_image_of_mem _ hu)
  have hbxy : b.packedLine.precedes x y :=
    (ho.2.2.2 x (hpin e.v1 e.u1 e.e1) y (hpin e.v2 e.u2 e.e2)
      ((precedes_line a ha e.v1 e.v2).2 hvlt.le)).2
  have onb : ∀ q ∈ b.packedLine.trace, ∃ w ∈ Icc (0 : ℝ) 1, q = pt (phi b.pos w) := by
    intro q hq
    rw [trace_line b hb] at hq
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hq
    exact ⟨w, hw, rfl⟩
  obtain ⟨w₁, hw1, ex⟩ := onb _ hbxy.1
  obtain ⟨w₂, hw2, ey⟩ := onb _ hbxy.2.1
  have bx : phi b.pos w₁ = phi a.pos v₁ := (OnePoint.coe_injective ex).symm
  have by' : phi b.pos w₂ = phi a.pos v₂ := (OnePoint.coe_injective ey).symm
  have hwlt : w₁ < w₂ := by
    have h := hbxy
    rw [ex, ey] at h
    refine lt_of_le_of_ne ((precedes_line b hb hw1 hw2).1 h) fun h' => hxy ?_
    rw [ex, ey, h']
  have ma : a.pos ∈ ({a.pos, b.pos, c.pos} : Set (ℝ → ℂ)) := by simp
  have mb : b.pos ∈ ({a.pos, b.pos, c.pos} : Set (ℝ → ℂ)) := by simp
  have mc : c.pos ∈ ({a.pos, b.pos, c.pos} : Set (ℝ → ℂ)) := by simp
  have hv1lt : v₁ < 1 := hvlt.trans_le e.v2.2
  have hv2pos : 0 < v₂ := e.v1.1.trans_lt hvlt
  have mid : ∀ w ∈ Ioo w₁ w₂, phi b.pos w ∈ D ∪ J := by
    intro w hw
    have hw01 : w ∈ Ioo (0 : ℝ) 1 := ⟨hw1.1.trans_lt hw.1, hw.2.trans_le hw2.2⟩
    have hwI := Ioo_subset_Icc_self hw01
    by_cases hA : phi b.pos w ∈ phi a.pos '' Icc 0 1
    · obtain ⟨s, hs', h⟩ := hA
      refine Or.inr (Or.inl ⟨s, ⟨?_, ?_⟩, h⟩)
      · exact order_lo hs mb ma e.v1 hv1lt e.u1 e.e1 hw1 e.v1 hwI hs' bx rfl h hw.1
      · exact order_hi hs mb ma e.v2 hv2pos e.u2 e.e2 hw2 e.v2 hwI hs' by' rfl h hw.2
    by_cases hC : phi b.pos w ∈ phi c.pos '' Icc 0 1
    · obtain ⟨r, hr, h⟩ := hC
      refine Or.inr (Or.inr ⟨r, ⟨?_, ?_⟩, h⟩)
      · exact order_lo hs mb mc e.v1 hv1lt e.u1 e.e1 hw1 e.u1 hwI hr bx e.e1.symm h hw.1
      · exact order_hi hs mb mc e.v2 hv2pos e.u2 e.e2 hw2 e.u2 hwI hr by' e.e2.symm h hw.2
    refine Or.inl ?_
    have hbd := (strip_lines hs b.pos mb).2
    have gapa : phi b.pos w ∈ dia '' upSet a.pos := by
      rcases side_cover ha (phi_diamond b.pos hw01) with h | h | h
      exacts [h, absurd h (phi_notMem_side hbd.1 hwI), absurd h hA]
    have gapc : phi b.pos w ∈ dia '' downSet c.pos := by
      rcases side_cover hc (phi_diamond b.pos hw01) with h | h | h
      exacts [absurd h (phi_notMem_side hbd.2 hwI), h, absurd h hC]
    set z := b.pos (logit w) with hz
    have hbz : phi b.pos w = dia z := phi_of_mem _ hw01
    have hzg : z ∈ a.gapRegion c := by
      rw [hbz] at gapa gapc
      exact ⟨(dia_injective.mem_set_image).1 gapa, (dia_injective.mem_set_image).1 gapc⟩
    obtain ⟨u₁', u₂', v₁', v₂', e', hz'⟩ := exists_exc hs ho hzg
    rw [← hbz] at hz'
    have hvlt' := e'.vlt hs ho
    have lo : v₁ ≤ v₁' := by
      by_contra hlt
      rw [not_le] at hlt
      have hv1pos : 0 < v₁ := e'.v1.1.trans_lt hlt
      obtain ⟨V, W, hV, hW, hVW, hcov, hcut⟩ := packed_cut hs ⟨hv1pos, hv1lt⟩ e.u1 e.e1
      have h1 : phi b.pos w ∈ W := (hcut _ mb w₁ hw1 bx).2 w ⟨hw.1, hw01.2⟩
      have h2 := (cell_cut e' hs ho hV hW hVW hcov (subset_closure hz') h1).2
      obtain ⟨m, hm1, hm2⟩ := exists_between (lt_min hlt hvlt')
      have hmV : phi a.pos m ∈ V := (hcut _ ma v₁ e.v1 rfl).1 m
        ⟨e'.v1.1.trans_lt hm1, hm2.trans_le (min_le_left _ _)⟩
      refine h2.le_bot ⟨hmV, ?_⟩
      rw [cell_closure e' hs ho]
      exact Or.inr (Or.inl ⟨m, ⟨hm1.le, (hm2.trans_le (min_le_right _ _)).le⟩, rfl⟩)
    have hi : v₂' ≤ v₂ := by
      by_contra hlt
      rw [not_le] at hlt
      have hv2lt : v₂ < 1 := hlt.trans_le e'.v2.2
      obtain ⟨V, W, hV, hW, hVW, hcov, hcut⟩ := packed_cut hs ⟨hv2pos, hv2lt⟩ e.u2 e.e2
      have h1 : phi b.pos w ∈ V := (hcut _ mb w₂ hw2 by').1 w ⟨hw01.1, hw.2⟩
      have h2 := (cell_cut e' hs ho hW hV hVW.symm (by rwa [union_comm] at hcov)
        (subset_closure hz') h1).2
      obtain ⟨m, hm1, hm2⟩ := exists_between (max_lt hlt hvlt')
      have hmW : phi a.pos m ∈ W := (hcut _ ma v₂ e.v2 rfl).2 m
        ⟨(le_max_left _ _).trans_lt hm1, hm2.trans_le e'.v2.2⟩
      refine h2.le_bot ⟨hmW, ?_⟩
      rw [cell_closure e' hs ho]
      exact Or.inr (Or.inl ⟨m, ⟨((le_max_right _ _).trans_lt hm1).le, hm2.le⟩, rfl⟩)
    have pin1 : phi a.pos v₁' ∈ phi c.pos '' Icc 0 1 := ⟨u₁', e'.u1, e'.e1.symm⟩
    have pin2 : phi a.pos v₂' ∈ phi c.pos '' Icc 0 1 := ⟨u₂', e'.u2, e'.e2.symm⟩
    have ev1 : v₁' = v₁ := by
      rcases lo.eq_or_lt with h | h
      · exact h.symm
      exact absurd pin1 (e.mid_a hs ho ⟨h, hvlt'.trans_le hi⟩)
    have ev2 : v₂' = v₂ := by
      rcases hi.eq_or_lt with h | h
      · exact h
      exact absurd pin2 (e.mid_a hs ho ⟨lo.trans_lt hvlt', h⟩)
    have eu1 : u₁' = u₁ := injOn_phi hc e'.u1 e.u1 (by rw [← e'.e1, ← e.e1, ev1])
    have eu2 : u₂' = u₂ := injOn_phi hc e'.u2 e.u2 (by rw [← e'.e2, ← e.e2, ev2])
    rw [eu1, eu2, ev1, ev2] at hz'
    exact hz'
  have hbw := between_line b hb hw1 hw2 hwlt
  rw [← ex, ← ey] at hbw
  have m0 : v₁ ∈ Icc v₁ v₂ := ⟨le_rfl, hvlt.le⟩
  have inside : ∀ w ∈ Icc w₁ w₂, phi b.pos w ∈ D ∪ J := by
    intro w hw
    rcases hw.1.eq_or_lt with h | h
    · exact Or.inr (Or.inl ⟨v₁, m0, by rw [← h, bx]⟩)
    rcases hw.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inl ⟨v₂, ⟨hvlt.le, le_rfl⟩, by rw [h', by']⟩)
    exact mid w ⟨h, h'⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have outside : ∀ w ∈ Icc (0 : ℝ) 1, phi b.pos w ∈ D ∪ J → w ∈ Icc w₁ w₂ := by
    intro w hw hm
    rw [← hcl] at hm
    constructor
    · by_contra hlt
      rw [not_le] at hlt
      have hv1pos : 0 < v₁ := by
        refine lt_of_le_of_ne e.v1.1 fun h => ?_
        have : w₁ = 0 := injOn_phi hb hw1 h00 (by rw [bx, ← h, phi_zero, phi_zero])
        exact (this ▸ hlt).not_ge hw.1
      obtain ⟨V, W, hV, hW, hVW, hcov, hcut⟩ := packed_cut hs ⟨hv1pos, hv1lt⟩ e.u1 e.e1
      obtain ⟨m, hm1, hm2⟩ := exists_between hvlt
      have hmW : phi a.pos m ∈ W := (hcut _ ma v₁ e.v1 rfl).2 m ⟨hm1, hm2.trans_le e.v2.2⟩
      have hmc : phi a.pos m ∈ closure D := by
        rw [hcl]
        exact Or.inr (Or.inl ⟨m, ⟨hm1.le, hm2.le⟩, rfl⟩)
      have h2 := (cell_cut e hs ho hV hW hVW hcov hmc hmW).2
      rcases hw.1.eq_or_lt with h | h
      · rw [← h, phi_zero, hcl] at hm
        rcases hm with hm | ⟨s, hs', h'⟩ | ⟨r, hr, h'⟩
        · exact neg_one_notMem_diamond (cell_diamond e hm)
        · have : s = 0 := injOn_phi ha ⟨e.v1.1.trans hs'.1, hs'.2.trans e.v2.2⟩ h00
            (by rw [h', phi_zero])
          exact hv1pos.not_ge (this ▸ hs'.1)
        · have : r = 0 := injOn_phi hc ⟨e.u1.1.trans hr.1, hr.2.trans e.u2.2⟩ h00
            (by rw [h', phi_zero])
          have hu0 : u₁ = 0 := le_antisymm (this ▸ hr.1) e.u1.1
          have : v₁ = 0 := injOn_phi ha e.v1 h00 (by rw [e.e1, hu0, phi_zero, phi_zero])
          exact hv1pos.ne' this
      · exact h2.le_bot ⟨(hcut _ mb w₁ hw1 bx).1 w ⟨h, hlt⟩, hm⟩
    · by_contra hlt
      rw [not_le] at hlt
      have hv2lt : v₂ < 1 := by
        refine lt_of_le_of_ne e.v2.2 fun h => ?_
        have : w₂ = 1 := injOn_phi hb hw2 h11 (by rw [by', h, phi_one, phi_one])
        exact (this ▸ hlt).not_ge hw.2
      obtain ⟨V, W, hV, hW, hVW, hcov, hcut⟩ := packed_cut hs ⟨hv2pos, hv2lt⟩ e.u2 e.e2
      obtain ⟨m, hm1, hm2⟩ := exists_between hvlt
      have hmV : phi a.pos m ∈ V := (hcut _ ma v₂ e.v2 rfl).1 m ⟨e.v1.1.trans_lt hm1, hm2⟩
      have hmc : phi a.pos m ∈ closure D := by
        rw [hcl]
        exact Or.inr (Or.inl ⟨m, ⟨hm1.le, hm2.le⟩, rfl⟩)
      have h2 := (cell_cut e hs ho hW hV hVW.symm (by rwa [union_comm] at hcov) hmc hmV).2
      rcases hw.2.eq_or_lt with h | h
      · rw [h, phi_one, hcl] at hm
        rcases hm with hm | ⟨s, hs', h'⟩ | ⟨r, hr, h'⟩
        · exact one_notMem_diamond (cell_diamond e hm)
        · have : s = 1 := injOn_phi ha ⟨e.v1.1.trans hs'.1, hs'.2.trans e.v2.2⟩ h11
            (by rw [h', phi_one])
          exact hv2lt.not_ge (this ▸ hs'.2)
        · have : r = 1 := injOn_phi hc ⟨e.u1.1.trans hr.1, hr.2.trans e.u2.2⟩ h11
            (by rw [h', phi_one])
          have hu1 : u₂ = 1 := le_antisymm e.u2.2 (this ▸ hr.2)
          have : v₂ = 1 := injOn_phi ha e.v2 h11 (by rw [e.e2, hu1, phi_one, phi_one])
          exact hv2lt.ne this
      · exact h2.le_bot ⟨(hcut _ mb w₂ hw2 by').2 w ⟨hlt, h⟩, hm⟩
  have htrace : phi b.pos '' Icc w₁ w₂ = phi b.pos '' Icc 0 1 ∩ (D ∪ J) := by
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨mem_image_of_mem _ ⟨hw1.1.trans hw.1, hw.2.trans hw2.2⟩, inside w hw⟩
    · rintro ⟨⟨w, hw, rfl⟩, hm⟩
      exact mem_image_of_mem _ (outside w hw hm)
  have hmeet : (phi b.pos '' Ioo w₁ w₂ ∩ D).Nonempty := by
    by_contra hcon
    have onJ : phi b.pos '' Ioo w₁ w₂ ⊆ phi a.pos '' Icc v₁ v₂ ∪ phi c.pos '' Icc u₁ u₂ := by
      rintro p ⟨w, hw, rfl⟩
      rcases mid w hw with h | h
      · exact absurd ⟨_, mem_image_of_mem _ hw, h⟩ hcon
      · exact h
    have both : ∀ p ∈ phi b.pos '' Ioo w₁ w₂, p ∈ phi a.pos '' Icc v₁ v₂ →
        p ∈ phi c.pos '' Icc u₁ u₂ → False := by
      rintro p ⟨w, hw, rfl⟩ ⟨s, hs', h⟩ ⟨r, hr, h'⟩
      have hwI : w ∈ Icc (0 : ℝ) 1 := ⟨hw1.1.trans hw.1.le, hw.2.le.trans hw2.2⟩
      rcases hs'.1.eq_or_lt with hh | hh
      · exact hw.1.ne' (injOn_phi hb hwI hw1 (by rw [← h, ← hh, bx]))
      rcases hs'.2.eq_or_lt with hh' | hh'
      · exact hw.2.ne (injOn_phi hb hwI hw2 (by rw [← h, hh', by']))
      exact e.mid_a hs ho ⟨hh, hh'⟩
        ⟨r, ⟨e.u1.1.trans hr.1, hr.2.trans e.u2.2⟩, h'.trans h.symm⟩
    have hpre : IsPreconnected (phi b.pos '' Ioo w₁ w₂) :=
      isPreconnected_Ioo.image _ (continuous_phi hb).continuousOn
    have one : phi b.pos '' Ioo w₁ w₂ ⊆ phi a.pos '' Icc v₁ v₂ ∨
        phi b.pos '' Ioo w₁ w₂ ⊆ phi c.pos '' Icc u₁ u₂ := by
      by_contra h
      rw [not_or, not_subset, not_subset] at h
      obtain ⟨⟨p, hp, hpa'⟩, ⟨q, hq, hqc'⟩⟩ := h
      obtain ⟨z, hz, hza, hzc⟩ := isPreconnected_closed_iff.1 hpre _ _
        (arc_isCompact ha).isClosed (arc_isCompact hc).isClosed onJ
        ⟨q, hq, (onJ hq).resolve_right hqc'⟩ ⟨p, hp, (onJ hp).resolve_left hpa'⟩
      exact both z hz hza hzc
    obtain ⟨s, hs1, hs2⟩ := exists_between hwlt
    obtain ⟨t, ht1, ht2⟩ := exists_between hs2
    have hs0 : 0 < s := hw1.1.trans_lt hs1
    have ht0 : t < 1 := ht2.trans_le hw2.2
    have hsub : phi b.pos '' Icc s t ⊆ phi b.pos '' Ioo w₁ w₂ :=
      image_mono (Icc_subset_Ioo hs1 ht2)
    rcases one with h | h
    · exact hs.2.2.2.2.2 (arc_shared hs.1 hs.2.1 hs0 ht1 ht0
        ((hsub.trans h).trans (image_mono (Icc_subset_Icc e.v1.1 e.v2.2))))
    · have h' := arc_shared hs.2.2.1 hs.2.1 hs0 ht1 ht0
        ((hsub.trans h).trans (image_mono (Icc_subset_Icc e.u1.1 e.u2.2)))
      apply hs.2.2.2.2.2
      have hpos : (c.project 0).pos = (a.project 0).pos := by
        funext τ
        change Complex.exp (c.pos τ) + 0 = Complex.exp (a.pos τ) + 0
        rw [congrFun hs.2.2.2.1 τ]
        change Complex.exp (deck 1 (a.pos τ)) + 0 = _
        rw [show deck 1 (a.pos τ) = a.pos τ + 2 * (Real.pi : ℂ) * I by
          simp [deck, fullTurn], Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have hI : (c.project 0).I = (a.project 0).I := by
        change c.I = a.I
        rw [hs.1.1, hs.2.2.1.1]
      obtain ⟨p, hp, q, hq, r, hr, m, hm, h1, h2, h3⟩ := h'
      refine ⟨p, hI ▸ hp, q, hI ▸ hq, r, hr, m, hm, h1, h2, ?_⟩
      rw [← h3]
      simp only [Passage.piece, hpos]
  refine ⟨?_, ?_, ?_⟩
  · rw [hent', hext']
    exact hbxy
  · change (b.packedLine.between l.entry l.exit).trace = b.packedLine.trace ∩ closure l.room
    rw [hent', hext', hclroom, trace_line b hb, hbw.1, htrace,
      image_inter pt_inj]
  · change ((b.packedLine.between l.entry l.exit).openTrace ∩ l.room).Nonempty
    rw [hent', hext', hbw.2, hroom]
    obtain ⟨p, hp, hpD⟩ := hmeet
    exact ⟨pt p, mem_image_of_mem _ hp, mem_image_of_mem _ hpD⟩

theorem cells (hs : StripData a b c) (ho : OrderedPins a b c) :
    (∀ U, IsComp (a.gapRegion c) U → ∃ x y, Cell a c U x y) ∧
    ∀ l : Lens, l.incident a c → l.crosses b.packedLine := by
  refine ⟨fun U hU => ?_, cells_cross hs ho⟩
  obtain ⟨u₁, u₂, v₁, v₂, e, rfl⟩ := exc_of_isComp hs ho hU
  exact ⟨_, _, cell_isCell e hs ho⟩

end IGBlueprint.Lib.N29_5
