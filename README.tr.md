# Kuantum p-Wasserstein maliyet operatörlerinin iç içeliği

[English](README.md)

Bunth, Pitrik, Titkos ve Virosztek'in **Sanı 9**'u için bir ispat. Kaynak makale: *Wasserstein distances and divergences of order p by quantum channels* ([arXiv:2501.08066](https://arxiv.org/abs/2501.08066)). Open Quantum Problems kataloğundaki [C14](https://openquantumproblems.com/p/C14) problemi.

**Teorem.** Her ayrılabilir Hilbert uzayı $\mathcal H$ ve her $0<p\le p'\le\infty$ için $\mathbf C_p(\mathcal H)\subseteq\mathbf C_{p'}(\mathcal H)$. Burada $\mathbf C_p$, $\sum_A|A\otimes I^T-I\otimes A^T|^p$ biçimindeki maliyet operatörlerinin kümesidir.

Kaynak makale $\dim\mathcal H\le3$ ve $p'=\infty$ durumlarını ispatlıyor. Bu not her boyutu kapsıyor. Makalenin Önerme 13'üyle birlikte, $\dim\mathcal H\ge3$ için:
- $(0,1]$ aralığında tüm kümeler aynı;
- $[1,\infty)$ aralığında kümeler kesin olarak büyüyor.

## Önceki ispatlar

Daha önce iki ispat var. İkisi de 15 Kasım 2026 tarihli, ikisi de hakemden geçmedi.

1. **En erken iddia:** `the-omega-institute/trureturing` deposundaki [#30875](https://github.com/the-omega-institute/trureturing/pull/30875) numaralı çekme isteği, 15 Kasım 2026'da 15:08 UTC'de birleşti. Bu, içermenin sonlu üsler ($0<p\le q<\infty$) için Lean 4 ispatı; $|x-y|^p$ için bir sinüs integrali gösterimi ve sonlu moment ayrışımı kullanıyor. Maliyeti transpozsuz cebirsel tensör çarpımında tanımlı; makalenin operatörleriyle bağlantı düz yazıyla gerekçelendiriliyor. $p'=\infty$ durumu makalenin Önerme 15'inden geliyor. Bu ispatın üreteç sayılarıyla yazılmış hâli sonra çıktı (H. Ma ve W. Zhang, Zenodo, 3 Ara 2026, [doi:10.5281/zenodo.24768016](https://doi.org/10.5281/zenodo.24768016)).
2. Aynı gün daha sonra yayımlanan ön baskı: *Quantum transport cost cones: exponent monotonicity, sharp operator-norm approximation and the sign of the centred cost* (Anonymous, Zenodo, 15 Nov 2026, [doi:10.5281/zenodo.24261889](https://doi.org/10.5281/zenodo.24261889)). Sanı 9'u en fazla $n(n-1)/2$ terim sınırıyla birlikte tam olarak ispatlıyor; Mendel–Naor gömmesini ve Ball'un sıkıştırmasını kullanıyor.

Buradaki ispat bunlardan bağımsız bulundu ve farklı, daha temel bir yol izliyor; ama ilk ispat değil. [C14](https://openquantumproblems.com/p/C14) kaydı üç ispatı bu sırayla listeliyor. Kayıttaki "Lean verified" rozeti `lean/` klasöründeki formalizasyona dayanıyor (aşağıya bakın); o formalizasyon içermeyi makalenin operatörleri için tamamlanmış tensör çarpımında ifade ediyor.

## Fikir

1. Makalenin Lemma 7'si sayesinde soru, sonlu noktalı doğru yarı-metriklerinin kuvvetlerinden oluşan konilere iniyor.
2. **$p<1$:** aralık-kesik integrali $|x-y|^p$ veriyor.
3. **$1<p<p'$:** rampa fonksiyonları aynı ağırlıkla yine $|x-y|^p$ veriyor.
4. Koni kapalı olduğu için Carathéodory teoremi sonlu toplam sağlıyor.

## İçerik

- `paper/`: makale (PDF ve LaTeX).
- `scripts/`: sayısal ve kesin doğrulamalar. Ayrıntılar İngilizce README'de.

Gereksinim: Python 3 ile `numpy`, `scipy` ve `sympy`.

## Lean formalizasyonu

`lean/` klasöründe ana teoremin Lean 4 formalizasyonu var. Katkı [@kimihiro64](https://github.com/kimihiro64) tarafından [#1](https://github.com/blgymtr/quantum-wasserstein-nestedness/pull/1) ile geldi. Lean ve Mathlib v4.34.0'a sabitli.

Denetlenen başlıca ifadeler (`QuantumWasserstein` ad alanında):

| Tanım | İfade |
|---|---|
| `classicalNestedness` | Her sonlu etiket ailesi ve her gerçel $0<p\le q$ için klasik doğru konisinde iç içelik, kesin sonlu tanıkla |
| `costClass_nested` | Gerçel $0<p\le q$ için $\mathbf C_p(\mathcal H)\subseteq\mathbf C_q(\mathcal H)$ |
| `costClass_eq_one` | $0<p\le1$ için $\mathbf C_p(\mathcal H)=\mathbf C_1(\mathcal H)$ |
| `costClass_le_infinity` | $\mathbf C_p(\mathcal H)$, makalenin (28) denklemindeki operatör-normu limit kümesinde |
| `fourLabel_exact` | `diag(0,1,2,3)` için kesin rasyonel ayrışım |

Lean'de $\mathcal H$ herhangi bir karmaşık Hilbert uzayı. $\mathbf C_p$ ise sonlu spektrumlu, sınırlı, öz-eşlenik sonlu sayıda gözlenebilirden kuruluyor. Sonlu boyutta bu, bütün gözlenebilirler demek.

Denetlemek için:

```
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

Derleme hatasız ve `sorry` olmadan bitiyor. `Audit.lean`'daki her `#print axioms` satırı yalnız `propext`, `Classical.choice` ve `Quot.sound` gösteriyor. 18 Aralık 2026'da `5a2c21b` commit'inde denetlendi.

Formalize edilmeyenler: terim sayısı için Carathéodory sınırı, kesin içerme ve ıraksama sonuçları, kutrit için alternatif üç terimli formül. Denetlenen ispatlar bunların hiçbirini kullanmıyor. Bölüm bölüm eşleme için [Lean eki](lean/README.md) (İngilizce).

## Durum

Hakem incelemesinden geçmedi. Ana teorem Lean'de makineyle denetlendi (yukarıya bakın). İspat bir yapay zekâ sisteminin (Claude, Anthropic) yardımıyla bulundu; her adım elle ve sayısal olarak kontrol edildi.

## Lisans

Kod: MIT. Makale metni: CC BY 4.0.
