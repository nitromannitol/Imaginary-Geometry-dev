import IGBlueprint.Lib.N50_2FinLsp
import IGBlueprint.Lib.N50_2FinDew
import IGBlueprint.Lib.N50_2FinRlm
import IGBlueprint.Lib.N7_4FinAN

/-!
# Node 50.2, `LawStep`: the source of each disk

`Smp`: the geometry of one sample. `exists_src`: each disk of the band lies over a source. `cell_det`: for one valid cell of a disk, the field of the
cell is the same function of the field of its source for all samples with the same record. `chord_of`: the piece of the path in the disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (gaps)
open IGBlueprint.Lib.N47_2FinLaw (Cod Rel Btw)
open IGBlueprint.Lib.N57_2Fin (Jc Gc Arc0 Is arc_of disk_conn cell_uniq)
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

variable {d d' : Host} {F F' : SphereMap} {C C' : Chamber} {Z Z' : BankPair} {T T' : Chamber} {c c' : RoundCell} {x x' : Src}

/-- The disk `T` lies over the source. -/
def Src.over (d : Host) (F : SphereMap) (T : Chamber) : Src → Prop :=
  Sum.elim (Ltr d T) fun x => Cde d x.1 x.2 ∧ T = x.2.cham.image (F ∘ exchange)

/-- The conclusion of the geometric steps for one disk. -/
def Src.con (d : Host) (F : SphereMap) (Z : BankPair) (T : Chamber) (x : Src) : Prop :=
  ∃ (c : RoundCell) (a : ℝ) (ha : 0 < a), Val d Z T c ∧ c.coverField d.K d.q d.g = dilField (inv_pos.2 (inv_pos.2 ha)) (x.fld d) ∧
    match x with
    | .inl l => EqOn (ovr d ∘ c.f) (l.chartAt d.u ∘ dilation a) (closure half) ∧
        T.piece (pth d) = (Gc d.K (low d l)).map (c.f ∘ dilation a⁻¹ ∘ exchange)
    | .inr y => EqOn c.f (F ∘ exchange ∘ y.2.sp ∘ dilation a) (closure half) ∧
        T.piece (pth d) = (y.2.cham.piece ((closing d).map exchange)).map (F ∘ exchange)

/-- **The geometry of one sample.** -/
structure Smp (d : Host) (F : SphereMap) (C : Chamber) (Z : BankPair) : Prop where
  clean : d.clean
  site : Site d
  res : resolved d
  tame : Tame d
  fra : Fra d F C
  band : BandEq d F C Z
  con : ∀ T ∈ Z.disks, ∀ x : Src, x.over d F T → x.con d F Z T

theorem tame_ae (I : Inp) : Every Tame := by
  intro K z L R hK hR
  filter_upwards [N63_1Fin.arcsStep I K z L R hK hR, rz_ae I K z L R hK hR] with h h1 h2 i j hc
  obtain ⟨-, -, b1, b2, -⟩ := (h1 i j hc).band
  obtain ⟨ι, x, Q⟩ := h2 i j hc
  obtain ⟨E, E', D, H⟩ := Q.rlu
  exact ⟨fun s => by cases s <;> [exact b1.2.2; exact b2.2.2], fun s => by
    cases s <;> [exact N29_5Fin.lineArc_continuousOn H.str.lc; exact N29_5Fin.lineArc_continuousOn H.str.la]⟩

theorem smp_ae (h1 : LaterStep) (h2 : InnerStep) (hb : BandForm) (hs : SiteStep) (hr : ResStep) (hp : PathStep) (hc : CovStep) (I : Inp) :
    Every fun d => ∃ F C Z, Smp d F C Z := by
  intro K z L R hK hR
  filter_upwards [h1 I K z L R hK hR, h2 I K z L R hK hR, hb I K z L R hK hR, hs I K z L R hK hR, hr I K z L R hK hR, hp I K z L R hK hR,
    tame_ae I K z L R hK hR] with h a1 a2 a3 a4 a5 a6 a7 i j hcl
  obtain ⟨F, C, hF⟩ := hc _ hK hcl (a4 i j hcl) (a5 i j hcl)
  have hC := a6 i j hcl F C hF
  obtain ⟨Z, hZ⟩ := a3 i j hcl F C hF hC
  refine ⟨F, C, Z, hcl, a4 i j hcl, a5 i j hcl, a7 i j hcl, hF, hZ, fun T hT x hx => ?_⟩
  rcases x with l | ⟨n, e⟩
  · obtain ⟨c, a, ha, b1, b2, b3, b4⟩ := a1 i j hcl F C Z hF hC hZ T hT l hx
    exact ⟨c, a, ha, b1, b3, b2, b4⟩
  · obtain ⟨c, a, ha, b1, b2, b3, b4⟩ := a2 i j hcl F C Z hF hC hZ T hT n e hx.1 hx.2
    exact ⟨c, a, ha, b1, b3, b2, b4⟩

/-! ### The band -/

theorem Smp.is (S : Smp d F C Z) : Is Z (pth d) := by
  obtain ⟨-, -, -, -, ⟨h1, -, h2, h3⟩, -⟩ := S.band.bnd.shape
  exact ⟨h1, h2, h3⟩

theorem Smp.arc (S : Smp d F C Z) (s : Side) : Arc0 (Z s) :=
  arc_of S.is S.band.bnd.shape.2.1 S.band.bnd.shape.1.2.1 s

theorem Smp.apart (S : Smp d F C Z) (hT : T ∈ Z.disks) (hT' : T' ∈ Z.disks) (h : T ≠ T') : Disjoint T.U T'.U :=
  S.is.ord.2.2.2.2.1 T hT T' hT' h

theorem ovr_inj (S : Smp d F C Z) : InjOn (ovr d) Z.occupied := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := S.band.bnd.shape
  have hi : InjOn d.inC (closure half) := S.clean.2.2.2.1
  have hm : MapsTo (coverIn d.q) Z.occupied half := fun p hp => by
    obtain ⟨T, hT, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨z, hz, rfl⟩ := S.is.disk T hT hp
    rw [N57_2Fin.coverIn_pt hz]; exact ⟨_, N57_2Fin.gi_mem S.site.q_mem hz, rfl⟩
  refine hi.comp ?_ fun p hp => subset_closure (hm hp)
  exact (N36_2Fin.inj_toHalf S.site.q_mem).injOn.comp h (mapsTo_univ _ _)

theorem ovr_maps (S : Smp d F C Z) (hT : T ∈ Z.disks) : MapsTo (ovr d) T.U (onSphere (d.C.window d.z)) := fun p hp => by
  obtain ⟨z, hz, rfl⟩ := S.is.disk T hT hp
  have h1 : d.C.chartAt d.z '' half = pt '' points (d.C.window d.z) := N34_5FinPrj.img_window S.clean.2.1.1.1 _
  show d.inC (coverIn d.q (pt z)) ∈ pt '' points (d.C.window d.z)
  rw [N57_2Fin.coverIn_pt hz, ← h1]
  exact ⟨_, ⟨_, N57_2Fin.gi_mem S.site.q_mem hz, rfl⟩, rfl⟩

/-! ### Sources -/

/-- **Each disk lies over a source.** -/
theorem exists_src (S : Smp d F C Z) (hcode : ∀ B ∈ gaps (bnk d), ∃ n e, Cde d n e ∧ e.cham = B) (hT : T ∈ Z.disks) : ∃ x : Src, x.over d F T := by
  rcases S.band.bnd.disks T hT with ⟨h, -⟩ | ⟨-, -, l, h1, h2, -, -, f, -, -, h3, -⟩
  · obtain ⟨B, hB, e⟩ := S.band.ins T hT h
    obtain ⟨n, c, h1, h2⟩ := hcode B hB
    exact ⟨.inr (n, c), h1, by rw [e, ← h2]⟩
  · exact ⟨.inl l, ⟨h1, h2⟩, h3⟩

theorem over_ok (S : Smp d F C Z) (hT : T ∈ Z.disks) (h : x.over d F T) : x.ok d := by
  rcases x with l | y
  · refine ⟨h.1, ?_⟩
    rw [← h.2.image_eq]
    exact image_subset_iff.2 (ovr_maps S hT)
  · exact h.1

theorem over_apart (S : Smp d F C Z) (hT : T ∈ Z.disks) (hT' : T' ∈ Z.disks) (hne : T ≠ T') (h : x.over d F T) (h' : x'.over d F T') :
    x.apart d x' := by
  rcases x with l | y <;> rcases x' with l' | y'
  · intro e
    obtain ⟨p, hp⟩ := (disk_conn hT).nonempty
    have h1 : ovr d p ∈ ovr d '' T'.U := by rw [h'.2.image_eq, ← e, ← h.2.image_eq]; exact ⟨p, hp, rfl⟩
    obtain ⟨p', hp', e1⟩ := h1
    have e2 := ovr_inj S (mem_iUnion₂.2 ⟨T', hT', hp'⟩) (mem_iUnion₂.2 ⟨T, hT, hp⟩) e1
    exact disjoint_left.1 (S.apart hT hT' hne) hp (e2 ▸ hp')
  · trivial
  · trivial
  · intro e
    exact hne (h.2.trans ((congrArg (fun B : Chamber => B.image (F ∘ exchange)) e).trans h'.2.symm))

/-! ### Two samples with the same record -/

theorem dil_half {a : ℝ} (ha : 0 < a) : MapsTo (dilation a) half half := by
  rintro _ ⟨z, hz, rfl⟩; exact ⟨_, N47_2FinLaw.dil_memH ha hz, rfl⟩

theorem dil_clos {a : ℝ} (ha : 0 < a) : MapsTo (dilation a) (closure half) (closure half) :=
  (dil_half ha).closure (N61_1.continuous_dilation ha.ne')

/-- The factor of the dilation is determined by the chart. -/
theorem dil_det {g G : SphereMap} {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') (hG : InjOn G half) (h : EqOn G (g ∘ dilation a) half)
    (h' : EqOn G (g ∘ dilation a') half) : a' = a := by
  have hI : ∀ {r : ℝ}, 0 < r → pt ((r : ℂ) * Complex.I) ∈ half := fun {r} hr => ⟨_, by
    show 0 < ((r : ℂ) * Complex.I).im; simpa using hr, rfl⟩
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have ha0' : (a' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha'.ne'
  have p1 := hI (inv_pos.2 ha)
  have p2 := hI (inv_pos.2 ha')
  have e1 : G (pt (((a⁻¹ : ℝ) : ℂ) * Complex.I)) = g (pt Complex.I) := by
    rw [h p1]; show g (pt _) = _; congr 2; push_cast; field_simp
  have e2 : G (pt (((a'⁻¹ : ℝ) : ℂ) * Complex.I)) = g (pt Complex.I) := by
    rw [h' p2]; show g (pt _) = _; congr 2; push_cast; field_simp
  have e3 := OnePoint.coe_injective (hG p1 p2 (e1.trans e2.symm))
  have e4 := mul_right_cancel₀ Complex.I_ne_zero e3
  exact (inv_injective (Complex.ofReal_injective e4)).symm

theorem ovr_same (h : Same d d') (hq : d'.q = d.q) : ovr d' = ovr d := by
  have hk : d'.k = d.k := congrArg dual h.K
  unfold ovr Host.inC Host.C
  rw [hq, hk, h.z, h.u, h.wz]

theorem bas_same (h : Same d d') : bas d' = bas d := by
  unfold bas word; rw [h.K, h.dep]

theorem lwa_same {l : Lens} (h : Same d d') (hl : Lwa d l) : Lwa d' l := by
  refine ⟨?_, hl.2⟩
  have hk : d'.k = d.k := congrArg dual h.K
  rw [hk, h.wu]; exact hl.1

theorem cde_same {n : ℕ} {e : Cod} (h : Same d d') (hl : Cde d n e) : Cde d' n e := by
  unfold Cde; rw [h.bnk, h.K, bas_same h]; exact hl

theorem sp_half {K : ℝ} {p : Word × ℝ} {L R : Curve} {n : ℕ} {e : Cod} (h : Rel K p L R n e) : MapsTo e.sp (closure half) (closure half) := by
  have h1 : MapsTo e.sp half half := by
    rintro _ ⟨z, hz, rfl⟩
    rw [h.val z (subset_closure hz)]; exact ⟨_, h.up z hz, rfl⟩
  exact h1.closure_of_continuousOn (N47_2FinLaw.sp_cont e)

theorem over_same (h : Same d d') (hq : d'.q = d.q) (hF : EqOn F' F (closure half)) (hx : x.over d F T) : x.over d' F' T := by
  rcases x with l | ⟨n, e⟩
  · refine ⟨lwa_same h hx.1, ?_⟩
    rw [ovr_same h hq, h.u]; exact hx.2
  · refine ⟨cde_same h hx.1, hx.2.trans ?_⟩
    have hr := hx.1.2
    have hs := sp_half hr
    have hE : MapsTo exchange (closure half) (closure half) := N17_2Raw.mapsTo_exchange
    have e1 : ∀ p ∈ closure half, (F ∘ exchange) p = (F' ∘ exchange) p := fun p hp => (hF (hE hp)).symm
    have hU : e.cham.U ⊆ closure half := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact subset_closure ⟨_, hr.up z hz, rfl⟩
    have k1 : (F ∘ exchange) '' e.cham.U = (F' ∘ exchange) '' e.cham.U := image_congr fun p hp => e1 p (hU hp)
    have k2 : (F ∘ exchange) e.cham.enter = (F' ∘ exchange) e.cham.enter := e1 _ (hs N17_2Chart.pole_mem)
    have k3 : (F ∘ exchange) e.cham.leave = (F' ∘ exchange) e.cham.leave := e1 _ (hs N17_2Chart.pt_zero_mem)
    show (⟨(F ∘ exchange) '' e.cham.U, (F ∘ exchange) e.cham.enter, (F ∘ exchange) e.cham.leave⟩ : Chamber) = ⟨_, _, _⟩
    rw [k1, k2, k3]

/-- The chart relation of a source. -/
def Src.shp (d : Host) (F : SphereMap) (f : SphereMap) (a : ℝ) : Src → Prop :=
  Sum.elim (fun l => EqOn (ovr d ∘ f) (l.chartAt d.u ∘ dilation a) (closure half)) fun y => EqOn f (F ∘ exchange ∘ y.2.sp ∘ dilation a) (closure half)

theorem Src.con.shp (h : x.con d F Z T) : ∃ (c : RoundCell) (a : ℝ) (ha : 0 < a), Val d Z T c ∧
    c.coverField d.K d.q d.g = dilField (inv_pos.2 (inv_pos.2 ha)) (x.fld d) ∧ x.shp d F c.f a := by
  obtain ⟨c, a, ha, h1, h2, h3⟩ := h
  refine ⟨c, a, ha, h1, h2, ?_⟩
  rcases x with l | y
  · exact h3.1
  · exact h3.1

theorem shp_det (S : Smp d F C Z) (hT : T ∈ Z.disks) (h : Same d d') (hq : d'.q = d.q) (hF : EqOn F' F (closure half)) (hx : x.over d F T)
    {f f' : SphereMap} {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') (hf : StripChart f T.U T.leave T.enter) (hff : EqOn f' f (closure half))
    (h1 : x.shp d F f a) (h2 : x.shp d' F' f' a') : a' = a := by
  rcases x with l | ⟨n, e⟩
  · refine dil_det (g := l.chartAt d.u) (G := ovr d ∘ f) ha ha' ?_ (h1.mono subset_closure) fun p hp => ?_
    · refine InjOn.comp (t := T.U) ((ovr_inj S).mono (subset_biUnion_of_mem (u := fun C : Chamber => C.U) hT)) (hf.2.mono subset_closure) ?_
      exact hf.1.1.1.2.2.1.mapsTo
    · have h3 := h2 (subset_closure hp)
      rw [ovr_same h hq, h.u] at h3
      show ovr d (f p) = _
      rw [← hff (subset_closure hp)]; exact h3
  · have hs := sp_half hx.1.2
    have hE : MapsTo exchange (closure half) (closure half) := N17_2Raw.mapsTo_exchange
    refine dil_det (g := F ∘ exchange ∘ e.sp) (G := f) ha ha' (hf.2.mono subset_closure) (fun p hp => h1 (subset_closure hp)) fun p hp => ?_
    have h3 := h2 (subset_closure hp)
    rw [hff (subset_closure hp)] at h3
    exact h3.trans (hF (hE (hs (dil_clos ha' (subset_closure hp)))))

theorem shp_congr {f f' : SphereMap} {a : ℝ} (hff : EqOn f' f (closure half)) (h : x.shp d F f a) : x.shp d F f' a := by
  rcases x with l | y
  · intro p hp
    show ovr d (f' p) = _
    rw [hff hp]; exact h hp
  · intro p hp; rw [hff hp]; exact h hp

/-- **The field of a valid cell** is one function of the field of its source for all samples with the same record. -/
theorem cell_det (hD : DetStep) (hK : narrow d.K) (S : Smp d F C Z) (hT : T ∈ Z.disks) (hc : Val d Z T c) (hx : x.over d F T) :
    ∃ (a : ℝ) (ha : 0 < a), ∀ d' F' C' Z', Smp d' F' C' Z' → Same d d' → d'.q = d.q →
      Z' = Z ∧ x.over d' F' T ∧ x.shp d' F' c.f a ∧ c.coverField d.K d.q d'.g = dilField (inv_pos.2 (inv_pos.2 ha)) (x.fld d') := by
  obtain ⟨c₀, a, ha, b1, -, b3⟩ := (S.con T hT x hx).shp
  obtain ⟨u1, -⟩ := cell_uniq b1.1 hc.1 (S.is.disk T hT) S.arc hT
  refine ⟨a, ha, fun d' F' C' Z' S' hs hq => ?_⟩
  obtain ⟨-, hF, rfl⟩ := hD d d' F F' C C' Z Z' hK S.clean S'.clean S.site S'.site S.res S'.res S.tame hs S.fra S'.fra S.band S'.band
  have ho := over_same hs hq hF hx
  obtain ⟨c', a', ha', e1, e2, e3⟩ := (S'.con T hT x ho).shp
  have hv : c'.coverValid d.K .bare d.q Z' T := by have := e1.1; rwa [hs.K, hq] at this
  obtain ⟨u2, u3⟩ := cell_uniq hv hc.1 (S.is.disk T hT) S.arc hT
  have ea : a' = a := shp_det S hT hs hq hF hx ha ha' b1.1.1.1 (u2.trans u1.symm) b3 e3
  subst ea
  rw [hs.K, hq] at e2
  exact ⟨rfl, ho, shp_congr u2.symm e3, by rw [← u3, e2]⟩

theorem same_refl (d : Host) : Same d d := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### The path in a disk -/

/-- **The piece of the path in a disk** is the chord of the field of the cell, if the graph of the source scales, stays in the half-plane, and an inner
cell draws its piece. -/
theorem chord_of (S : Smp d F C Z) (hT : T ∈ Z.disks) (hc : Val d Z T c) (hx : x.over d F T)
    (h0 : (Gc d.K (x.fld d)).trace ⊆ closure half) {a : ℝ} (ha : 0 < a) (hsh : x.shp d F c.f a)
    (h1 : Gc d.K (c.coverField d.K d.q d.g) = (Gc d.K (x.fld d)).map (dilation (a⁻¹)⁻¹))
    (h2 : ∀ y, x = .inr y → y.2.cham.piece ((closing d).map exchange) = (Gc d.K (y.2.act d.K (ofl d))).map (y.2.sp ∘ exchange)) :
    T.piece (pth d) = (Gc d.K (c.coverField d.K d.q d.g)).map (c.f ∘ exchange) := by
  obtain ⟨c₀, a₀, ha₀, b1, -, b3⟩ := S.con T hT x hx
  obtain ⟨u1, -⟩ := cell_uniq b1.1 hc.1 (S.is.disk T hT) S.arc hT
  have ea : a = a₀ := by
    refine Eq.symm ?_
    refine shp_det S hT (same_refl d) rfl (eqOn_refl F _) hx ha ha₀ hc.1.1.1 u1 hsh ?_
    rcases x with l | y
    · exact b3.1
    · exact b3.1
  subst ea
  have hE : MapsTo exchange (closure half) (closure half) := N17_2Raw.mapsTo_exchange
  have hEc := N17_2Rev.continuous_exchange
  have hcf : ContinuousOn c.f (closure half) := hc.1.1.1.1.1.2
  have hdc : Continuous (dilation a⁻¹) := N61_1.continuous_dilation (inv_pos.2 ha).ne'
  have hdd : Continuous (dilation (a⁻¹)⁻¹) := N61_1.continuous_dilation (inv_pos.2 (inv_pos.2 ha)).ne'
  have hd1 := dil_clos (inv_pos.2 ha)
  have hd2 := dil_clos (inv_pos.2 (inv_pos.2 ha))
  have hex : ∀ p, exchange (dilation (a⁻¹)⁻¹ p) = dilation a⁻¹ (exchange p) := fun p => N7_4Fin.exch_dil (inv_pos.2 ha) p
  rw [h1, N60_4Fin.map_comp hdd.continuousOn ((hcf.comp hEc.continuousOn hE).mono (by
    rintro _ ⟨p, hp, rfl⟩; exact hd2 (h0 hp)))]
  rcases x with l | ⟨n, e⟩
  · rw [b3.2]
    refine N60_4Fin.map_congr fun p hp => ?_
    show c₀.f (dilation a⁻¹ (exchange p)) = c.f (exchange (dilation (a⁻¹)⁻¹ p))
    rw [hex]; exact u1 (hd1 (hE (h0 hp)))
  · have hs := sp_half hx.1.2
    have hFc : ContinuousOn F (closure half) := S.fra.strip.1.1.2
    have h0' : (Gc d.K (e.act d.K (ofl d))).trace ⊆ closure half := h0
    have h2' : e.cham.piece ((closing d).map exchange) = (Gc d.K (e.act d.K (ofl d))).map (e.sp ∘ exchange) := h2 (n, e) rfl
    have k1 : ContinuousOn (e.sp ∘ exchange) (Gc d.K (e.act d.K (ofl d))).trace := ((N47_2FinLaw.sp_cont e).comp hEc.continuousOn hE).mono h0'
    have k2 : ContinuousOn (F ∘ exchange) ((e.sp ∘ exchange) '' (Gc d.K (e.act d.K (ofl d))).trace) := (hFc.comp hEc.continuousOn hE).mono (by
      rintro _ ⟨p, hp, rfl⟩; exact hs (hE (h0' hp)))
    refine b3.2.trans ?_
    show (e.cham.piece ((closing d).map exchange)).map (F ∘ exchange) = (Gc d.K (e.act d.K (ofl d))).map _
    rw [h2', N60_4Fin.map_comp k1 k2]
    refine N60_4Fin.map_congr fun p hp => ?_
    show F (exchange (e.sp (exchange p))) = c.f (exchange (dilation (a⁻¹)⁻¹ p))
    have hp' := hd1 (hE (h0 hp))
    rw [hex, ← u1 hp', b3.1 hp']
    show _ = F (exchange (e.sp (dilation a (dilation a⁻¹ (exchange p)))))
    congr 3
    induction exchange p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt z = pt ((a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z))
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]

end IGBlueprint.Lib.N50_2Fin
