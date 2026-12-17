# Kuantum p-Wasserstein maliyet operatörlerinin iç içeliği

[English](README.md)

Bunth, Pitrik, Titkos ve Virosztek'in **Sanı 9**'u için bir ispat. Kaynak makale: *Wasserstein distances and divergences of order p by quantum channels* ([arXiv:2501.08066](https://arxiv.org/abs/2501.08066)). Open Quantum Problems kataloğundaki [C14](https://openquantumproblems.com/p/C14) problemi.

**Teorem.** Her ayrılabilir Hilbert uzayı $\mathcal H$ ve her $0<p\le p'\le\infty$ için $\mathbf C_p(\mathcal H)\subseteq\mathbf C_{p'}(\mathcal H)$. Burada $\mathbf C_p$, $\sum_A|A\otimes I^T-I\otimes A^T|^p$ biçimindeki maliyet operatörlerinin kümesidir.

Kaynak makale $\dim\mathcal H\le3$ ve $p'=\infty$ durumlarını ispatlıyor. Bu not her boyutu kapsıyor. Makalenin Önerme 13'üyle birlikte, $\dim\mathcal H\ge3$ için:
- $(0,1]$ aralığında tüm kümeler aynı;
- $[1,\infty)$ aralığında kümeler kesin olarak büyüyor.

## Önceki ispat

Daha önce yayımlanmış hakemsiz bir ön baskı, *Quantum transport cost cones: exponent monotonicity, sharp operator-norm approximation and the sign of the centred cost* (Anonymous, Zenodo, 15 Nov 2026, [doi:10.5281/zenodo.24261889](https://doi.org/10.5281/zenodo.24261889)), Sanı 9'u en fazla $n(n-1)/2$ terim sınırıyla birlikte tam olarak ispatlıyor. Mendel–Naor gömmesini ve Ball'un sıkıştırmasını kullanıyor. Buradaki ispat bundan bağımsız bulundu ve farklı, daha temel bir yol izliyor; ama ilk ispat değil.

## Fikir

1. Makalenin Lemma 7'si sayesinde soru, sonlu noktalı doğru yarı-metriklerinin kuvvetlerinden oluşan konilere iniyor.
2. **$p<1$:** aralık-kesik integrali $|x-y|^p$ veriyor.
3. **$1<p<p'$:** rampa fonksiyonları aynı ağırlıkla yine $|x-y|^p$ veriyor.
4. Koni kapalı olduğu için Carathéodory teoremi sonlu toplam sağlıyor.

## İçerik

- `paper/`: makale (PDF ve LaTeX).
- `scripts/`: sayısal ve kesin doğrulamalar. Ayrıntılar İngilizce README'de.

Gereksinim: Python 3 ile `numpy`, `scipy` ve `sympy`.

## Durum

Hakem incelemesinden geçmedi. İspat bir yapay zekâ sisteminin (Claude, Anthropic) yardımıyla bulundu; her adım elle ve sayısal olarak kontrol edildi.

## Lisans

Kod: MIT. Makale metni: CC BY 4.0.
