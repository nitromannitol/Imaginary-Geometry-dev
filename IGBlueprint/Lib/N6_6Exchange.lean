import IGBlueprint.Lib.N6_6Region

/-! Order reversal on the canonical clocks and transport of the incident region. -/
set_option autoImplicit false
noncomputable section
open Set
namespace IGBlueprint.Lib.N6_6Exchange
open N6_6Region
local notation "I" => unitInterval

variable {C Y : Curve} {p q : Pocket} {x : ℝ}

/-- End exchange reverses the order on the canonical clock, which in general is not
the affine reversal of the old clock. -/
theorem reverse_clock (hs : C.Simple) :
    ∃ f : I → I, StrictAnti f ∧ Function.Surjective f ∧
      ∀ t, (changeEnds C).run (f t) = exchange (C.run t) := by
  let a := N17_2Chart.comp exchange (N17_2Rev.revRaw C.rep)
    N17_2Rev.continuous_exchange.continuousOn (fun _ => mem_univ _)
  have hi : Function.Injective a := by
    intro s t h
    exact unitInterval.symm_involutive.injective
      (N7_1C.injective_rep hs (N7_1C.exchange_injective h))
  have hm := (N4_3Rep.Phi_mono a).strictMono_of_injective (N4_5B.Phi_inj hi)
  refine ⟨N4_3Rep.Phi a ∘ unitInterval.symm, fun _ _ h =>
    hm (unitInterval.symm_lt_symm.2 h),
    (N4_3Rep.Phi_surj a (N4_5B.clock_pos hi)).comp unitInterval.symm_involutive.surjective, ?_⟩
  intro t
  rw [N17_2Ends.changeEnds_eq]
  change (Curve.ofRaw a).run (N4_3Rep.Phi a (unitInterval.symm t)) = _
  rw [N4_5B.run_Phi hi, N17_2Chart.run_coe]
  change exchange (C.rep (unitInterval.symm (unitInterval.symm t))) = _
  rw [unitInterval.symm_symm]

theorem reverse_segment (hs : Y.Simple) {a b : Sph} (hab : Y.precedes a b) :
    (changeEnds Y).precedes (exchange b) (exchange a) ∧
    ((changeEnds Y).between (exchange b) (exchange a)).trace =
      exchange '' (Y.between a b).trace := by
  obtain ⟨f,hf,hsur,hr⟩ := reverse_clock hs
  have hs' := N6_6Pocket.simple_changeEnds hs
  have ha := N17_2Step.firstTime_spec hab.1
  have hb := N17_2Step.firstTime_spec hab.2.1
  let u : I := ⟨_,ha.1⟩
  let v : I := ⟨_,hb.1⟩
  have huv : u ≤ v := hab.2.2
  have hle := hf.antitone huv
  have mem : ∀ t : I, exchange (Y.run t) ∈ (changeEnds Y).trace :=
    fun t => ⟨_, (f t).2, hr t⟩
  have hft : ∀ t : I, (changeEnds Y).firstTime {exchange (Y.run t)} = (f t : ℝ) := by
    intro t
    obtain ⟨ht,he⟩ := N17_2Step.firstTime_spec (mem t)
    exact hs' ht (f t).2 (he.trans (hr t).symm)
  have hau : Y.run u = a := ha.2
  have hbv : Y.run v = b := hb.2
  have hfa := hft u
  have hfb := hft v
  rw [hau] at hfa
  rw [hbv] at hfb
  refine ⟨⟨hbv ▸ mem v, hau ▸ mem u, by rw [hfb,hfa]; exact hle⟩, ?_⟩
  unfold Curve.between
  rw [hfa,hfb,N15_1.trace_part _ (f v).2.1 hle (f u).2.2,
    N15_1.trace_part _ ha.1.1 hab.2.2 hb.1.2]
  change (changeEnds Y).run '' Icc (f v : ℝ) (f u : ℝ) = exchange '' (Y.run '' Icc (u : ℝ) (v : ℝ))
  ext z
  constructor
  · rintro ⟨s,hs,rfl⟩
    have hsI := Icc_subset_Icc (f v).2.1 (f u).2.2 hs
    obtain ⟨t,ht⟩ := hsur ⟨s,hsI⟩
    have hts : (f t : ℝ) = s := congrArg Subtype.val ht
    rw [← hts] at hs ⊢
    exact ⟨_, ⟨(t:ℝ), ⟨hf.le_iff_ge.1 hs.2, hf.le_iff_ge.1 hs.1⟩, rfl⟩, (hr t).symm⟩
  · rintro ⟨_, ⟨s,hs,rfl⟩,rfl⟩
    let t : I := ⟨s, Icc_subset_Icc u.2.1 v.2.2 hs⟩
    exact ⟨_, ⟨hf.antitone (show t ≤ v from hs.2), hf.antitone (show u ≤ t from hs.1)⟩, hr t⟩

theorem flip_mem {D : Region} {z : Sph} :
    exchange z ∈ exchange '' D ↔ z ∈ D :=
  N7_1C.exchange_injective.mem_set_image

theorem flip_closure (D : Region) :
    closure (exchange '' D) = exchange '' closure D := by
  have h := N17_2Rev.continuous_exchange
  refine Subset.antisymm ?_ (image_closure_subset_closure_image h)
  intro z hz
  refine ⟨exchange z, ?_, N3_2.exchange_exchange z⟩
  have hm : MapsTo exchange (exchange '' D) D := by
    rintro _ ⟨u, hu, rfl⟩
    rwa [N3_2.exchange_exchange]
  exact hm.closure h hz

theorem flip_half (C : Curve) :
    MapsTo exchange (half \ C.trace) (half \ (changeEnds C).trace) := by
  rintro z ⟨hz,hn⟩
  refine ⟨N17_2Raw.mapsTo_exchange_half hz, ?_⟩
  rwa [N6_6Pocket.trace_changeEnds, flip_mem]

theorem unflip_half (C : Curve) :
    MapsTo exchange (half \ (changeEnds C).trace) (half \ C.trace) := by
  rintro z ⟨hz,hn⟩
  refine ⟨N17_2Raw.mapsTo_exchange_half hz, fun h => hn ?_⟩
  rw [N6_6Pocket.trace_changeEnds]
  exact ⟨_,h,N3_2.exchange_exchange z⟩

theorem flip_dom {y : ℝ} (hp : N9_8.ispec C x p) (hq : N9_8.ispec (changeEnds C) y q)
    (he : exchange (realPt x) = realPt y) :
    exchange '' onSphere p.dom = onSphere q.dom := by
  have ho : IsOpenMap exchange := by
    intro U hU
    have h : exchange '' U = exchange ⁻¹' U := by
      ext z
      rw [mem_preimage, ← flip_mem (D := U) (z := exchange z), N3_2.exchange_exchange]
    rw [h]
    exact hU.preimage N17_2Rev.continuous_exchange
  refine region_at ⟨ho _ (dom_region hp.1).1,
    (dom_region hp.1).2.image exchange N17_2Rev.continuous_exchange.continuousOn⟩
    (dom_region hq.1) ((image_mono (dom_in hp.1)).trans (flip_half C).image_subset)
    (dom_in hq.1) ?_ (dom_closed hq.1) (N6_6.not_mem_trace hq) ?_ (base_closure hq.1 hq.2.1)
  · rw [flip_closure]
    rintro _ ⟨⟨z,hz,rfl⟩,hm⟩
    have hh := unflip_half C hm
    rw [N3_2.exchange_exchange] at hh
    exact mem_image_of_mem _ (dom_closed hp.1 ⟨hz,hh⟩)
  · rw [flip_closure, ← he]
    exact mem_image_of_mem _ (base_closure hp.1 hp.2.1)

/-- The first and last visits to the closed component exchange roles. -/
theorem flip_ends (hs : C.Simple) (hp : p.ofChord C) (hq : q.ofChord (changeEnds C))
    (hd : exchange '' onSphere p.dom = onSphere q.dom) :
    q.entry = exchange p.exit ∧ q.exit = exchange p.entry := by
  obtain ⟨f,hf,hsur,hr⟩ := reverse_clock hs
  let a : I := ⟨p.first, hp.1, hp.2.1.le.trans hp.2.2.1⟩
  let b : I := ⟨p.last, hp.1.trans hp.2.1.le, hp.2.2.1⟩
  let c : I := ⟨q.first, hq.1, hq.2.1.le.trans hq.2.2.1⟩
  let d : I := ⟨q.last, hq.1.trans hq.2.1.le, hq.2.2.1⟩
  have hab : a ≤ b := hp.2.1.le
  have hiff : ∀ t : I, f t ∈ Icc c d ↔ t ∈ Icc a b := by
    intro t
    change (f t : ℝ) ∈ Icc q.first q.last ↔ (t : ℝ) ∈ Icc p.first p.last
    rw [← run_mem hq (N6_6Pocket.simple_changeEnds hs) (f t).2,
      ← run_mem hp hs t.2, hr, ← hd, flip_closure, flip_mem]
  have hfba : Icc (f b) (f a) = Icc c d := by
    ext u
    obtain ⟨t,rfl⟩ := hsur u
    rw [hiff, mem_Icc, hf.le_iff_ge, hf.le_iff_ge, mem_Icc, and_comm]
  have he := (Icc_eq_Icc_iff (hf.antitone hab)).mp hfba
  unfold Pocket.entry Pocket.exit
  rw [hq.2.2.2.2.1.1.2.1, hq.2.2.2.2.1.1.2.2,
    hp.2.2.2.2.1.1.2.1, hp.2.2.2.2.1.1.2.2]
  change (changeEnds C).run c = exchange (C.run b) ∧
    (changeEnds C).run d = exchange (C.run a)
  rw [← he.1, ← he.2, hr, hr]
  exact ⟨rfl,rfl⟩

/-- On the complement of the holder, membership in a closed disk is the only
localization test needed for a pasted branch. -/
theorem follows_flip {y : ℝ} {s : Side} (hs : C.Simple) (hy : Pasted C Y s)
    (hp : N9_8.ispec C x p) (hq : N9_8.ispec (changeEnds C) y q)
    (he : exchange (realPt x) = realPt y) (hps : p.side = s) :
    q.follows (changeEnds Y) ∧
      (changeEnds Y).trace ∩ (onSphere q.dom ∪ q.base) ⊆
        ((changeEnds Y).between q.entry q.exit).trace := by
  have hd := flip_dom hp hq he
  obtain ⟨heq,hxq⟩ := flip_ends hs hp.1 hq.1 hd
  have hf := hy.2.2.2.1 p hp.1 hps
  obtain ⟨hprec, htr⟩ := reverse_segment hy.2.1 hf.1
  unfold Pocket.follows
  rw [heq,hxq,htr,← hd,flip_closure]
  refine ⟨⟨hprec,image_mono hf.2⟩, ?_⟩
  rw [N6_6Pocket.trace_changeEnds]
  rintro _ ⟨⟨z,hz,rfl⟩, h⟩
  apply mem_image_of_mem
  apply pasted_local hp.1 hs hy
  refine ⟨hz, ?_⟩
  rcases h with h | h
  · exact Or.inl (flip_mem.1 h)
  have hc := base_closure hq.1 h
  rw [← hd, flip_closure, flip_mem] at hc
  rcases closed_cases hp.1 hc with h' | h' | ⟨t, -, rfl⟩
  · exact Or.inl h'
  · exact Or.inr h'
  exact (disjoint_left.1 hq.1.2.2.2.2.2.2.1 h
    (N17_2Ends.image_trace_subset C (mem_image_of_mem _ (N9_8.run_mem_trace C t)))).elim

theorem follows_mark {w : Word} (hw : w.ordered) (hc : Holder C .right w)
    (hy : Pasted C Y .right) {m : ℝ × ℝ} (hm : m ∈ w.right) (hm0 : m.1 ≠ 0)
    (hq : N9_8.ispec (changeEnds C) (-(m.1)⁻¹) q) :
    q.follows (changeEnds Y) ∧
      (changeEnds Y).trace ∩ (onSphere q.dom ∪ q.base) ⊆
        ((changeEnds Y).between q.entry q.exit).trace := by
  have hx : realPt m.1 ∉ C.trace :=
    fun h => disjoint_left.1 hc.2.2.2 (show m.1 ∈ w.sites .right \ {0} from ⟨⟨m.2,hm⟩,hm0⟩) h
  obtain ⟨p,hp⟩ := N6_6Pocket.exists_ispec hc.1 hc.2.1.1 hc.2.1.2.1 hc.2.1.2.2 hx
  have hnonneg : 0 ≤ m.1 := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.1 hm
    rw [← hi]
    exact hw.2.2.2 i
  refine follows_flip hc.1 hy hp hq ?_ (N6_6.side_eq_of_sign (N6_6.ispec_sign hp) ?_)
  · unfold realPt
    rw [N6_3.exchange_pt (by exact_mod_cast hm0)]
    push_cast
    rfl
  · change 0 < (1:ℝ) * m.1
    rw [one_mul]
    exact hnonneg.lt_of_ne hm0.symm

end IGBlueprint.Lib.N6_6Exchange
