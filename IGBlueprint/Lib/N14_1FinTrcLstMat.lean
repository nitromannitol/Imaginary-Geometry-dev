import IGBlueprint.Lib.N14_1FinTrcLstRmd

/-!
# The two last regions are the same

`Reg d φ` is the plane region of the data which remain. Its frontier is in `Rim`, the tip and `∞` (`Far.front`), and it does not meet them
(`Far.away`). For matching pockets both regions have the same rim and contain the half plane near the point `r` of `Match.wall`: `same`.
`pair`: the two charts differ by a chart `a` of the half plane, with inverse `b`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrcLst
open IGBlueprint
open IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint.Lib.N14_1FinTrcFwd (half_cases real_closed real_not pole_not isOpen_half half_conn)
open IGBlueprint.Lib.N9_3Fin (Cht ext)
open IGBlueprint.Lib.N13_1Fin (Sem)
open IGBlueprint.Lib.N77_3Fin.Sup (ext_out factor)
open QuantumZipper (H)

local notation "I" => unitInterval

variable {N : ℕ} {B : ℝ} {d d' : ChordData} {q q' : Side → Pok} {u v : ℂ → ℝ} {φ χ : SphereMap} {g g' : ℝ → ℝ}

/-! ### Charts which may glue boundary points -/

theorem sem_ext {f : SphereMap} (h : Sem f) : Extended f half (f '' half) := by
  have e : f '' half = pt '' (localCoord f '' H) := by
    ext p
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, (h.pt_eq hz).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨pt z, ⟨z, hz, rfl⟩, h.pt_eq hz⟩
  have hi : InjOn (localCoord f) H := fun z hz w hw e => by
    have h1 : f (pt z) = f (pt w) := by rw [h.pt_eq hz, h.pt_eq hw, e]
    exact OnePoint.coe_injective (h.injh ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ h1)
  refine ⟨⟨N1_2.isRegion_half, ⟨?_, N1_2.isRegion_half.2.image _ (h.cont.mono subset_closure)⟩, h.injh.bijOn_image, h.cont.mono subset_closure,
    fun z hz _ => ?_⟩, h.cont⟩
  · rw [e]; exact OnePoint.isOpenMap_coe _ (N3_2.open_upper_image h.diff hi)
  · have hz' : z ∈ H := N17_2Chart.mem_half.1 hz
    exact (h.diff z hz').differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz')

theorem good_sem (h : d.good) : Sem d.f where
  cont := h.2.1.2
  injh := h.2.1.1.2.2.1.injOn
  up := fun p hp => h.2.2 ⟨p, hp, rfl⟩
  diff := fun z hz => (h.2.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun e => pole_not (e ▸ h.2.2 ⟨_, ⟨z, hz, rfl⟩, rfl⟩)).differentiableWithinAt

theorem sem_comp {f : SphereMap} (h : Sem f) (hφ : Cht φ) : Sem (f ∘ φ) where
  cont := h.cont.comp hφ.cont hφ.maps
  injh := h.injh.comp (hφ.inj.mono subset_closure) hφ.up
  up := h.up.comp hφ.up
  diff := by
    refine (h.diff.comp hφ.diff hφ.mapsH).congr fun z hz => ?_
    show value (f (φ (pt z))) = value (f (pt (localCoord φ z)))
    rw [hφ.pt_eq hz]

/-- A connected set which meets an open set and not its frontier is in the open set. -/
theorem fill {S W : Set Sph} (hS : IsPreconnected S) (hW : IsOpen W) (hn : (S ∩ W).Nonempty) (hd : ∀ p ∈ S, p ∉ frontier W) : S ⊆ W := by
  refine hS.subset_left_of_subset_union hW isClosed_closure.isOpen_compl (disjoint_left.2 fun p hp hp' => hp' (subset_closure hp)) (fun p hp => ?_) hn
  by_cases h : p ∈ closure W
  · exact .inl (by_contra fun hn => hd p hp (by rw [hW.frontier_eq]; exact ⟨h, hn⟩))
  · exact .inr h

/-! ### The boundary of the region which remains -/

/-- The plane region of the data which remain. -/
def Reg (d : ChordData) (φ : SphereMap) : Set Sph := (d.f ∘ φ) '' half

theorem not_reg (h : d.good) {z : Sph} (hz : z ∈ closure half) (h1 : z ∉ half) : d.f z ∉ d.region := ext_out h.2.1 hz h1

/-- A point of the far cut on the line is an end. -/
theorem far_real (hs : ∀ j, Sct j (q j).κ' (q j).b' (q j).c') {j : Side} {t : ℝ} (ht : t ∈ I) (h : pt ((q j).κ' t) ∉ half) :
    t = 0 ∨ t = 1 := by
  by_contra hn
  rw [not_or] at hn
  exact h ⟨_, (hs j).up t ⟨lt_of_le_of_ne ht.1 (Ne.symm hn.1), lt_of_le_of_ne ht.2 hn.2⟩, rfl⟩

theorem free_far (hs : ∀ j, Sct j (q j).κ' (q j).b' (q j).c') {j : Side} {y : ℝ} (hy : (q j).free j y) (i : Side) : realPt y ∉ (q i).far := by
  rintro ⟨_, ⟨t, ht, rfl⟩, e⟩
  have h1 : y = (q i).b' ∨ y = (q i).c' := by
    rcases far_real hs ht (by rw [e]; exact real_not y) with rfl | rfl
    · rw [(hs i).zero] at e; exact .inl (real_inj e).symm
    · rw [(hs i).one] at e; exact .inr (real_inj e).symm
  have h2 : j = i := by
    rcases h1 with rfl | rfl
    · exact ray_ne hy.1 (hs i).out
    · exact ray_ne hy.1 (hs i).inn
  subst h2
  have h3 := (hs j).lt
  rcases h1 with e | e <;> rw [← e] at h3 <;> rcases hy.2 with h | h <;> try rw [← e] at h
  all_goals linarith

theorem Far.bdy (F : Far q φ g) (hs : ∀ j, Sct j (q j).κ' (q j).b' (q j).c') {z : Sph} (hz : z ∈ closure half) (h1 : z ∉ half) :
    (∃ j, φ z ∈ (q j).far ∩ half) ∨ (φ z ∉ half ∧ (φ z = pole ∨ φ z = pt 0 ∨ (∃ j, φ z ∈ (q j).far) ∨ ∃ j y, (q j).free j y ∧ φ z = realPt y)) := by
  rcases half_cases hz with h | rfl | ⟨x, rfl⟩
  · exact absurd h h1
  · exact .inr ⟨by rw [F.top]; exact pole_not, .inl F.top⟩
  by_cases hx : ∀ j, x ∉ Ioo (g (min (q j).b' (q j).c')) (g (max (q j).b' (q j).c'))
  swap
  · push Not at hx
    obtain ⟨j, hj⟩ := hx
    exact .inl ⟨j, F.cut j x hj⟩
  obtain ⟨y, hy, e⟩ := F.real x hx
  refine .inr ⟨by rw [e]; exact real_not y, .inr ?_⟩
  by_cases h0 : y = 0
  · exact .inl (by rw [e, h0, real_zero])
  obtain ⟨j, hj⟩ : ∃ j : Side, y ∈ j.ray := by
    rcases lt_or_gt_of_ne h0 with h | h
    · exact ⟨.left, by show 0 < (-1 : ℝ) * y; linarith⟩
    · exact ⟨.right, by show 0 < (1 : ℝ) * y; linarith⟩
  refine .inr ?_
  rw [e]
  have h2 := (not_congr (in_pocket (hs j))).1 (hy j)
  by_cases h3 : |y| = |(q j).c'|
  · exact .inl ⟨j, _, ⟨1, ⟨zero_le_one, le_rfl⟩, (hs j).one⟩, by rw [abs_inj (le_of_lt hj) (le_of_lt (hs j).inn) h3]; rfl⟩
  by_cases h4 : |y| = |(q j).b'|
  · exact .inl ⟨j, _, ⟨0, ⟨le_rfl, zero_le_one⟩, (hs j).zero⟩, by rw [abs_inj (le_of_lt hj) (le_of_lt (hs j).out) h4]; rfl⟩
  refine .inr ⟨j, y, ⟨hj, ?_⟩, rfl⟩
  by_contra hn
  rw [not_or, not_lt, not_lt] at hn
  exact h2 ⟨hj, lt_of_le_of_ne hn.1 (Ne.symm h3), lt_of_le_of_ne hn.2 h4⟩

/-- **The region does not meet the rim.** -/
theorem Far.away (F : Far q φ g) (h : Poks N B d q u v) {p : Sph} (hp : p ∈ Reg d φ) : p ∉ Rim d q ∧ p ≠ d.f (pt 0) ∧ p ≠ pole := by
  obtain ⟨w, hw, rfl⟩ := hp
  have hr : d.f (φ w) ∈ d.region := ⟨_, F.cht.up hw, rfl⟩
  refine ⟨?_, fun e => ?_, fun e => pole_not (e ▸ h.good.2.2 hr)⟩
  · rintro ⟨j, ⟨r, hr', e⟩ | ⟨y, hy, e⟩⟩
    · have hrc : r ∈ closure half := by
        obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hr'; exact N6_1.pt_mem_closure_half' ((h.ok j).sct'.nonneg ht)
      by_cases h1 : r ∈ half
      · have h2 := h.good.2.1.1.2.2.1.injOn h1 (F.cht.up hw) e
        exact disjoint_left.1 (F.off j) ⟨w, hw, rfl⟩ (h2 ▸ hr')
      · exact not_reg h.good hrc h1 (by rw [e]; exact hr)
    · exact not_reg h.good (real_closed y) (real_not y) (by rw [e]; exact hr)
  · have h1 : pt 0 ∉ half := by rw [← real_zero]; exact real_not 0
    exact not_reg h.good N17_2Chart.pt_zero_mem h1 (e ▸ hr)

theorem reg_ext (F : Far q φ g) (h : Poks N B d q u v) : Extended (d.f ∘ φ) half (Reg d φ) := sem_ext (sem_comp (good_sem h.good) F.cht)

/-- **The frontier of the region.** -/
theorem Far.front (F : Far q φ g) (h : Poks N B d q u v) {p : Sph} (hp : p ∈ frontier (Reg d φ)) : p ∈ Rim d q ∨ p = d.f (pt 0) ∨ p = pole := by
  have E := reg_ext F h
  rw [E.1.2.1.1.frontier_eq] at hp
  have h1 : p ∈ (d.f ∘ φ) '' closure half :=
    closure_minimal (image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn E.2).isClosed hp.1
  obtain ⟨z, hz, rfl⟩ := h1
  rcases F.bdy (fun j => (h.ok j).sct') hz fun h2 => hp.2 ⟨z, h2, rfl⟩ with ⟨j, h2, _⟩ | ⟨_, h2 | h2 | ⟨j, h2⟩ | ⟨j, y, hy, h2⟩⟩
  · exact .inl ⟨j, .inl ⟨_, h2, rfl⟩⟩
  · exact .inr (.inr (by show d.f (φ z) = _; rw [h2]; exact (h.ends _ pole_closed).2 rfl))
  · exact .inr (.inl (by show d.f (φ z) = _; rw [h2]))
  · exact .inl ⟨j, .inl ⟨_, h2, rfl⟩⟩
  · exact .inl ⟨j, .inr ⟨y, hy, by show _ = d.f (φ z); rw [h2]⟩⟩

/-- The tip is in the closure of the rim. -/
theorem tip_rim (h : Poks N B d q u v) (h1 : d.f (pt 0) ∈ half) : d.f (pt 0) ∈ closure (Rim d q ∩ half) := by
  have h2 : Tendsto (fun y : ℝ => d.f (realPt y)) (𝓝[>] 0) (𝓝 (d.f (pt 0))) := by
    have h3 : Continuous fun y : ℝ => d.f (realPt y) :=
      h.good.2.1.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) real_closed
    have h4 := h3.tendsto 0
    rw [real_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have hc : 0 < (q .right).c' := (sct_right (h.ok .right).sct').1
  refine mem_closure_of_tendsto h2 ?_
  filter_upwards [h2.eventually (isOpen_half.mem_nhds h1), Ioo_mem_nhdsGT hc] with y hy hy'
  refine ⟨⟨.right, .inr ⟨y, ⟨by show 0 < (1 : ℝ) * y; linarith [hy'.1], .inl ?_⟩, rfl⟩⟩, hy⟩
  rw [abs_of_pos hy'.1, abs_of_pos hc]; exact hy'.2

/-- **Near a boundary point away from the rim the half plane is in the region.** -/
theorem Far.near (F : Far q φ g) (h : Poks N B d q u v) {j : Side} {y : ℝ} (hy : (q j).free j y) {V : Set Sph} (hV : IsOpen V)
    (hyV : d.f (realPt y) ∈ V) (hR : V ⊆ (closure (Rim d q ∩ half))ᶜ) (hc : IsPreconnected (V ∩ half)) : V ∩ half ⊆ Reg d φ := by
  have E := reg_ext F h
  refine fill hc E.1.2.1.1 ?_ fun p hp hf => ?_
  · have h1 : d.f (realPt y) ∈ closure (Reg d φ) := by
      have h2 := E.2.image_closure ⟨realPt (g y), real_closed _, rfl⟩
      rwa [Function.comp_apply, F.eq y (free_out (fun j => (h.ok j).sct') hy)] at h2
    obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 h1 V hV hyV
    refine ⟨p, ⟨hp, ?_⟩, hp'⟩
    obtain ⟨w, hw, rfl⟩ := hp'
    exact (good_sem h.good).up (F.cht.up hw)
  · rcases F.front h hf with h1 | h1 | h1
    · exact hR hp.1 (subset_closure ⟨h1, hp.2⟩)
    · exact hR hp.1 (h1 ▸ tip_rim h (h1 ▸ hp.2))
    · exact pole_not (h1 ▸ hp.2)

/-! ### Matching pockets -/

theorem rim_eq (m : Match d d' q q') : Rim d q = Rim d' q' := by
  have key : ∀ {d d' : ChordData} {q q' : Side → Pok}, (∀ j, ∀ t ∈ I, d.f (pt ((q j).κ' t)) = d'.f (pt ((q' j).κ' t))) → Bnk d d' q q' →
      Rim d q ⊆ Rim d' q' := by
    rintro d d' q q' h1 h2 _ ⟨j, ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩ | ⟨y, hy, rfl⟩⟩
    · exact ⟨j, .inl ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, (h1 j t ht).symm⟩⟩
    · obtain ⟨y', h3, -, h4, -⟩ := h2 j y hy
      exact ⟨j, .inr ⟨y', h3, h4⟩⟩
  exact (key m.far m.bank).antisymm (key (fun j t ht => (m.far j t ht).symm) m.bank')

theorem match_symm (m : Match d d' q q') : Match d' d q' q := by
  refine ⟨m.up', m.up, fun j t ht => (m.far j t ht).symm, fun j => (m.near j).symm, m.tip.symm, m.bank', m.bank, m.inj', m.inj, ?_⟩
  obtain ⟨j, y, r, h1, h2, h3⟩ := m.wall
  obtain ⟨y', h4, -, h5, -⟩ := m.bank j y h1
  exact ⟨j, y', r, h4, h5.trans h2, by rwa [← rim_eq m]⟩

theorem reg_sub (F : Far q φ g) (F' : Far q' χ g') (h : Poks N B d q u v) (h' : Poks N B d' q' u v) (m : Match d d' q q') : Reg d φ ⊆ Reg d' χ := by
  have E := reg_ext F h
  have E' := reg_ext F' h'
  refine fill E.1.2.1.2.isPreconnected E'.1.2.1.1 ?_ fun p hp hf => ?_
  · obtain ⟨j, y, r, h1, h2, h3⟩ := m.wall
    obtain ⟨y', h4, -, h5, -⟩ := m.bank j y h1
    obtain ⟨V, hV, hrV, hVR, hVc⟩ := half_conn (realPt r) isClosed_closure.isOpen_compl h3
    obtain ⟨p, hp⟩ : (V ∩ half).Nonempty := mem_closure_iff.1 (real_closed r) V hV hrV
    exact ⟨p, F.near h h1 hV (by rwa [h2]) hVR hVc hp, F'.near h' h4 hV (by rwa [h5, h2]) (by rwa [← rim_eq m]) hVc hp⟩
  · obtain ⟨h1, h2, h3⟩ := F.away h hp
    rcases F'.front h' hf with h4 | h4 | h4
    · exact h1 (by rwa [rim_eq m])
    · exact h2 (by rw [h4, m.tip])
    · exact h3 h4

/-- **The two charts differ by a chart of the half plane.** -/
theorem pair (F : Far q φ g) (F' : Far q' χ g') (h : Poks N B d q u v) (h' : Poks N B d' q' u v) (m : Match d d' q q') :
    ∃ a b : SphereMap, Cht a ∧ Cht b ∧ (∀ z ∈ closure half, d'.f (χ (a z)) = d.f (φ z)) ∧ (∀ z ∈ closure half, b (a z) = z) ∧
      ∀ z ∈ closure half, a (b z) = z := by
  have E := reg_ext F h
  have E' := reg_ext F' h'
  obtain ⟨a, sa, ea⟩ := factor E' E (reg_sub F F' h h' m)
  obtain ⟨b, sb, eb⟩ := factor E E' (reg_sub F' F h' h (match_symm m))
  have h1 : ∀ z ∈ closure half, b (a z) = z := by
    refine EqOn.of_subset_closure (fun z hz => ?_) (sb.cont.comp sa.cont sa.maps) continuousOn_id subset_closure subset_rfl
    exact E.1.2.2.1.injOn (sb.up (sa.up hz)) hz ((eb _ (subset_closure (sa.up hz))).trans (ea z (subset_closure hz)))
  have h2 : ∀ z ∈ closure half, a (b z) = z := by
    refine EqOn.of_subset_closure (fun z hz => ?_) (sa.cont.comp sb.cont sb.maps) continuousOn_id subset_closure subset_rfl
    exact E'.1.2.2.1.injOn (sa.up (sb.up hz)) hz ((ea _ (subset_closure (sb.up hz))).trans (eb z (subset_closure hz)))
  exact ⟨a, b, ⟨sa.cont, fun x hx y hy e => by rw [← h1 x hx, ← h1 y hy, e], sa.up, sa.diff⟩,
    ⟨sb.cont, fun x hx y hy e => by rw [← h2 x hx, ← h2 y hy, e], sb.up, sb.diff⟩, ea, h1, h2⟩

end IGBlueprint.Lib.N14_1FinTrcLst
