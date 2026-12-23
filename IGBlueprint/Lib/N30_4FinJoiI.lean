import IGBlueprint.Lib.N30_4FinJoiH
import IGBlueprint.Lib.N28_4FinTrace

/-!
# Node 30.4, `OneMoreJoin`: the first stub of the last ray

`init_stub`: a cut of the last ray, before its last cut, at which the ray is still in a window off all pieces of
rays from other seeds. (A ray does not hit the other seeds, by `traceDimension`.) So the last request is joined
to the requests from the same seed only, and their integers are known by the clause `commonSeed` of 30.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinJoi

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3Fin IGBlueprint.Lib.N30_3FinAdv
  IGBlueprint.Lib.N30_3FinTd IGBlueprint.Lib.N30_4Fin

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}
  {r : SurveyRun d m Ω} {l : Ω → Fin n} {a b c β : Ω → RayCut} {x : Ω}

theorem live_xt {p : Seed} {V W : Window} {g : Ray} (h : Rg p V g) (hW : exitWindow W V) : Ray.live V g (xt V W g) :=
  ⟨lvl V W, exitTime_le hW.1 (h.adm _).tendsto fun hh =>
    ((h.adm (lvl V W)).leaves_sub (lvl_spec h hW hW.1) Subset.rfl).1 (lvl_spec h hW hh)⟩

omit [MeasurableSpace Ω] in
/-- A piece lies in the range of its ray. -/
theorem piece_range (H : Reg r x) (i : Fin m) :
    r.pieces x i ⊆ Ray.rangeAt d.b.U (d.z (r.s x i).label) (r.γ x (r.s x i).label) := by
  by_cases hi : r.active x i
  · rw [show r.pieces x i = (r.s x i).seen d.b.U d.z (r.γ x) from ite_eq_left hi]
    obtain ⟨k, t, ht, e⟩ := N30_2FinE.cut_seen (H.rg _) (H.fits i) hi (H.full i)
    show (r.s x i).atCut.pointsSeen _ _ _ ⊆ _
    rw [e]
    refine Subset.trans ?_ (subset_iUnion _ k)
    rw [(H.rg _).geometry_trace]
    exact image_mono (insert_subset_insert (image_mono (Iic_subset_Iic.2 ht)))
  · rw [show r.pieces x i = ∅ from ite_eq_right hi]; exact empty_subset _

/-- **The rays do not hit the other seeds.** -/
theorem ae_seeds (hs : d.samples P r.h r.γ) :
    ∀ᵐ x ∂P, ∀ i a, d.z a ≠ d.z i → d.z a ∉ Ray.rangeAt d.b.U (d.z i) (r.γ x i) := by
  obtain ⟨hp, hq, -, hf⟩ := hs
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun a => ?_
  by_cases h : d.z a = d.z i
  · exact ae_of_all _ fun x h' => absurd h h'
  · exact ((N28_4Fin.traceDimension d.b d.p hp hq P d.z d.θ r.h r.γ hf).2 i (d.z a) (hf.2.2.2.1 a).1 h).mono
      fun x hx _ => hx

/-- The pieces of the rays from other seeds than that of the label `l`. -/
def Fo (r : SurveyRun d m Ω) (l : Ω → Fin n) (x : Ω) : Set ℂ :=
  ⋃ i, ⋃ (_ : r.active x i ∧ d.z (r.s x i).label ≠ d.z (l x)), r.pieces x i

omit [MeasurableSpace Ω] in
theorem fo_closed (H : Reg r x) : IsClosed (Fo r l x) :=
  isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => H.pcs.closed i

theorem rd_fo [NeZero n] (hG : Geo P r) (hl : Recovers P r.Z l) (V : Fin n → Window)
    (hV : ∀ i, IsCompact (closure (points (V i)))) : Rd P r.Z {x | Disjoint (shut (d.z (l x)) (V (l x))) (Fo r l x)} := by
  have h0 : ∀ (a : Fin n) (i : Fin m), Rd P r.Z {x | r.active x i ∧ d.z (r.s x i).label ≠ d.z a} := fun a i => by
    refine (rd_of (act_rec hG) (S := {f | (f i).2 = true ∧ d.z (f i).1 ≠ d.z a}) (to_countable _).measurableSet).congr
      (ae_of_all _ fun x => ?_)
    show decide (r.active x i) = true ∧ _ ↔ _
    rw [decide_eq_true_iff]; rfl
  have h1 : ∀ (a : Fin n) (i : Fin m), Rd P r.Z ({x | l x = a} ∩ {x | r.active x i ∧ d.z (r.s x i).label ≠ d.z a} ∩
      {x | Disjoint (shut (d.z a) (V a)) (r.pieces x i)}ᶜ) := fun a i =>
    ((rd_of hl (measurableSet_singleton a)).inter (h0 a i)).inter
      (rd_disj hG ((hV a).image (continuous_id.add continuous_const)) i).compl
  refine (Rd.iUnion fun a => Rd.iUnion (h1 a)).compl.congr (ae_of_all _ fun x => ?_)
  simp only [mem_compl_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq, not_exists, Fo, disjoint_iUnion_right]
  constructor
  · intro h2 i hi
    by_contra h3
    exact h2 (l x) i ⟨⟨rfl, hi⟩, h3⟩
  · rintro h2 a i ⟨⟨rfl, h3⟩, h5⟩
    exact h5 (h2 i h3)

omit [MeasurableSpace Ω] in
theorem mr_eq {r : SurveyRun d m Ω} {x y : Ω} (hS : ∀ i j, r.sameComponent x i j ↔ r.sameComponent y i j)
    (hD : ∀ i j, r.sameComponent x i j → idx r x i - idx r y i = idx r x j - idx r y j) : Mr r x = Mr r y := by
  funext i j
  unfold Mr
  by_cases h : r.sameComponent x i j
  · have h' := (hS i j).1 h
    rw [ite_eq_left h, ite_eq_left h', J_sub h.1 h.2.1, J_sub h'.1 h'.2.1]
    have := hD i j h
    congr 1
    linarith
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((hS i j).2 h')]

/-- The requests which are joined to a request from the seed of the label `l`. -/
def Es (r : SurveyRun d m Ω) (l : Ω → Fin n) (x : Ω) (i : Fin m) : Prop :=
  ∃ i', r.sameComponent x i i' ∧ d.z (r.s x i').label = d.z (l x)

/-- The components after a stub off the other rays. -/
structure Stub (r : SurveyRun d m Ω) (l : Ω → Fin n) (b : Ω → RayCut) (x : Ω) : Prop where
  pos : b x ≠ .seed
  old : ∀ i j, (snocRun r l b).sameComponent x (Fin.castSucc i) (Fin.castSucc j) ↔ r.sameComponent x i j ∨ (Es r l x i ∧ Es r l x j)
  new : ∀ i, (snocRun r l b).sameComponent x (Fin.castSucc i) (Fin.last m) ↔ Es r l x i
  last : (snocRun r l b).sameComponent x (Fin.last m) (Fin.last m)

omit [MeasurableSpace Ω] in
theorem stub_of (H : Reg r x) (Hb : Reg (snocRun r l b) x) {t : ℝ} (hb : b x = .cut t)
    (hd : Disjoint (Sn d.b.U (d.z (l x)) (r.γ x (l x)) t) (Fo r l x)) : Stub r l b x := by
  have h0 : b x ≠ .seed := by rw [hb]; simp
  have hE : ∀ i, Ht r x (Sn d.b.U (d.z (l x)) (r.γ x (l x)) t) i ↔ Es r l x i := fun i => by
    constructor
    · rintro ⟨i', h1, y, hy, hyB⟩
      refine ⟨i', h1, ?_⟩
      by_contra h2
      exact disjoint_left.1 hd hyB (mem_iUnion₂.2 ⟨i', ⟨h1.2.1, h2⟩, hy⟩)
    · rintro ⟨i', h1, h2⟩
      refine ⟨i', h1, r.anchor x i', (H.pcs.conn i' ((active_iff H i').1 h1.2.1)).2, ?_⟩
      show d.z (r.s x i').label ∈ _
      rw [h2]; exact (sn_geo (H.rg (l x)) t).2.2
  refine ⟨h0, fun i j => ?_, fun i => ?_, (sc_self Hb _).2 (sn_active'.2 h0)⟩
  · rw [snoc_iff H hb, hE, hE]
  · rw [snoc_iff' H hb, hE]

omit [MeasurableSpace Ω] in
/-- **The relative integers at the stub are determined** by the older ones and those of the requests from one seed. -/
theorem stub_det {x y : Ω} (hx : Stub r l b x) (hy : Stub r l b y) (e1 : Mr r x = Mr r y)
    (e2 : ∀ i, ((snocRun r l b).s x i).label = ((snocRun r l b).s y i).label)
    (e3 : sd (snocRun r l b) x = sd (snocRun r l b) y) : Mr (snocRun r l b) x = Mr (snocRun r l b) y := by
  have s1 := fun i j => opt_eq (congrFun (congrFun e1 i) j)
  have l1 : ∀ i, (r.s x i).label = (r.s y i).label := fun i => by have := e2 i.castSucc; rwa [snoc_s, snoc_s] at this
  have l2 : l x = l y := by have := e2 (Fin.last m); rwa [snoc_last, snoc_last] at this
  have hE : ∀ i, Es r l x i ↔ Es r l y i := fun i =>
    exists_congr fun i' => and_congr (s1 i i').1 (by rw [l1 i', l2])
  let R := snocRun r l b
  let D : Fin (m + 1) → ℤ := fun i => idx R x i - idx R y i
  have d1 : ∀ i j, r.sameComponent x i j → D i.castSucc = D j.castSucc := fun i j h => by
    have h3 := (s1 i j).2 h
    have h4 := ((s1 i j).1).1 h
    rw [J_sub h.1 h.2.1, J_sub h4.1 h4.2.1] at h3
    show idx R x i.castSucc - idx R y i.castSucc = idx R x j.castSucc - idx R y j.castSucc
    simp only [R, sn_idx]
    linarith
  have d3 : ∀ i, Es r l x i → D i.castSucc = D (Fin.last m) := by
    rintro i ⟨i', h1, h2⟩
    refine (d1 _ _ h1).trans ?_
    have h3 := congrFun (congrFun e3 i'.castSucc) (Fin.last m)
    have ax : R.active x i'.castSucc ∧ R.active x (Fin.last m) := ⟨(sn_active i').2 h1.2.1, sn_active'.2 hx.pos⟩
    have ay : R.active y i'.castSucc ∧ R.active y (Fin.last m) :=
      ⟨(sn_active i').2 (((s1 i i').1).1 h1).2.1, sn_active'.2 hy.pos⟩
    unfold sd at h3
    rw [ite_eq_left ⟨ax.1, ax.2, by rw [snoc_s, snoc_last]; exact h2⟩,
      ite_eq_left ⟨ay.1, ay.2, by rw [snoc_s, snoc_last]; show d.z (r.s y i').label = d.z (l y); rw [← l1, ← l2]; exact h2⟩,
      J_sub ax.1 ax.2, J_sub ay.1 ay.2] at h3
    show idx R x _ - idx R y _ = idx R x _ - idx R y _
    linarith
  have hlc : ∀ (w : Ω), Stub r l b w → ∀ i, R.sameComponent w (Fin.last m) (Fin.castSucc i) ↔ Es r l w i := fun w hw i =>
    ⟨fun h => (hw.new i).1 (sc_symm h), fun h => sc_symm ((hw.new i).2 h)⟩
  refine mr_eq (fun i j => ?_) fun i j => ?_
  · refine Fin.lastCases (Fin.lastCases ?_ (fun j => ?_) j) (fun i => Fin.lastCases ?_ (fun j => ?_) j) i
    · exact iff_of_true hx.last hy.last
    · rw [hlc x hx, hlc y hy, hE]
    · rw [hx.new, hy.new, hE]
    · rw [hx.old, hy.old, (s1 i j).1, hE, hE]
  · refine Fin.lastCases (Fin.lastCases ?_ (fun j => ?_) j) (fun i => Fin.lastCases ?_ (fun j => ?_) j) i
    · exact fun _ => rfl
    · exact fun h => (d3 j ((hlc x hx j).1 h)).symm
    · exact fun h => d3 i ((hx.new i).1 h)
    · intro h
      rcases (hx.old i j).1 h with h | h
      · exact d1 _ _ h
      · exact (d3 _ h.1).trans (d3 _ h.2).symm

/-- **The first stub.** -/
theorem init_stub (hr : Geo P r) (hc : Kn P r l c) (hc0 : ∀ᵐ x ∂P, c x ≠ .seed) (hrel : r.relativeKnown P) :
    ∃ b : Ω → RayCut, Kn P r l b ∧ (∀ᵐ x ∂P, b x ≠ .seed) ∧ (∀ᵐ x ∂P, tcv (b x) ≤ tcv (c x)) ∧
      (snocRun r l b).relativeKnown P := by
  have hn : NeZero n := ⟨fun h => (h ▸ hc.lab.2.choose []).elim0⟩
  have hs := hr.1
  have hrg := (N30_2FinG.ae_rays hs).2
  have hz : ∀ i, d.z i ∈ points d.b.U := fun i => (hs.2.2.2.2.2.2.1 i).1
  obtain ⟨W, hW, hF⟩ := exists_family d.b.U d.z hz
  let G : ℕ → Set Ω := fun k => {x | Disjoint (shut (d.z (l x)) (W k (l x))) (Fo r l x)}
  have hG : ∀ k, Rd P r.Z (G k) := fun k => rd_fo hr hc.lab (W k) fun i => (hW k i).2.2.1
  have hex : ∀ᵐ x ∂P, ∃ k, x ∈ G k := by
    filter_upwards [ae_reg hr.fit, ae_seeds hs] with x H h1
    obtain ⟨k, -, h2⟩ := hF (l x) {0} ((· + d.z (l x)) ⁻¹' Fo r l x) isCompact_singleton isConnected_singleton rfl
      (singleton_subset_iff.2 (mem_around.2 (by rw [zero_add]; exact hz _)))
      ((fo_closed H).preimage (continuous_id.add continuous_const)) (disjoint_singleton_left.2 (by
        intro h2
        obtain ⟨i, hi, h3⟩ := mem_iUnion₂.1 h2
        have h4 : d.z (l x) ∈ r.pieces x i := by simpa using h3
        exact h1 _ _ hi.2.symm (piece_range H i h4)))
    refine ⟨k, disjoint_left.2 ?_⟩
    rintro _ ⟨w, hw, rfl⟩ hwO
    exact disjoint_left.1 h2 hw hwO
  let κ : Ω → ℕ := fun x => sInf {k | x ∈ G k}
  let b : Ω → RayCut := fun x => .cut (min (tcv (c x)) (ex d.b.U d.z W (r.γ x) (l x) (κ x)))
  have hκ : ∀ᵐ x ∂P, x ∈ G (κ x) ∧ ∀ k, x ∈ disjointed G k ↔ k = κ x := hex.mono fun x hx => by
    have h1 : x ∈ G (κ x) := Nat.sInf_mem hx
    have h2 : ∀ j < κ x, x ∉ G j := fun j hj => Nat.notMem_of_lt_sInf hj
    refine ⟨h1, fun k => ?_⟩
    rw [disjointed_eq_inter_compl]
    simp only [mem_inter_iff, mem_iInter, mem_compl_iff]
    constructor
    · rintro ⟨h3, h4⟩
      exact le_antisymm (not_lt.1 fun h => h4 _ h h1) (Nat.sInf_le h3)
    · rintro rfl; exact ⟨h1, h2⟩
  have hcl : ∀ᵐ x ∂P, Ray.live (around d.b.U (d.z (l x))) (r.γ x (l x)) (tcv (c x)) := by
    filter_upwards [hc.valid, hc.full, hc0] with x h1 h2 h3
    rw [cut_of h2 h3] at h1; exact h1
  have hb : Kn P r l b := by
    refine ⟨hc.lab, (Rd.const False).congr (ae_of_all _ fun x => ?_), fun t => ?_, ae_of_all _ fun x => by simp [b], ?_⟩
    · show False ↔ b x = .seed
      simp [b]
    · refine (Rd.iUnion fun k => ((hc.window hrg hW hc0 (Rd.disjointed hG k) k).time t).compl).compl.congr ?_
      filter_upwards [hκ] with x h1
      simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists, not_not, wc_bef, h1.2]
      show _ ↔ Bef (b x) t
      have h3 : Bef (b x) t ↔ tcv (c x) ≤ t ∨ ex d.b.U d.z W (r.γ x) (l x) (κ x) ≤ t := by
        simp [Bef, b, tcv]
      rw [h3]
      exact ⟨fun h => h _ rfl, fun h k hk => hk ▸ h⟩
    · filter_upwards [hcl] with x h1
      exact live_mono h1 (min_le_left _ _)
  have hGb : Geo P (snocRun r l b) := hb.geo hr
  have hst : ∀ᵐ x ∂P, Stub r l b x := by
    filter_upwards [ae_reg hr.fit, ae_reg hGb.fit, hκ, hcl] with x H Hb h1 h2
    refine stub_of H Hb rfl ((show Disjoint (shut _ _) _ from h1.1).mono_left ?_)
    exact seen_sub_closure (H.rg (l x)) (hW _ (l x)) (live_mono h2 (min_le_left _ _)) (min_le_right _ _)
  refine ⟨b, hb, ae_of_all _ fun x => by simp [b], ae_of_all _ fun x => min_le_left _ _, ?_⟩
  have R0 : Recovers P (snocRun r l b).Z r.Z :=
    ⟨hGb.meas, fun L => L.take m, measurable_take m, ae_of_all _ fun x => take_snocZ x⟩
  refine recovers_fac (N30_4Fin.Recovers.pair (N30_4Fin.Recovers.trans R0 hrel)
    (N30_4Fin.Recovers.pair (act_rec hGb) (seed_rec hGb))) _ hst fun x y hx hy hxy => ?_
  exact stub_det hx hy (congrArg Prod.fst hxy) (fun i => congrArg (fun q => (q.2.1 i).1) hxy)
    (congrArg (fun q => q.2.2) hxy)

end IGBlueprint.Lib.N30_4FinJoi
