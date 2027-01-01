PORTNAME=	ctl
DISTVERSION=	4.3
CATEGORIES=	devel
MASTER_SITES=	https://github.com/rurban/ctl/releases/download/${DISTVERSION}/
PKGNAMEPREFIX=	c-

MAINTAINER=	reini.urban@gmail.com
COMMENT=	C Container Template library, the C++ STL for C
WWW=		https://github.com/rurban/ctl

LICENSE=	MIT UNLICENSE
LICENSE_COMB=	multi
LICENSE_FILE_MIT=	${WRKSRC}/LICENSE

USES=		tar:xz
NO_ARCH=	yes
NO_BUILD=	yes

do-install:
	${MKDIR} ${STAGEDIR}${PREFIX}/include/ctl/bits
	${INSTALL_DATA} ${WRKSRC}/ctl/*.h ${STAGEDIR}${PREFIX}/include/ctl
	${INSTALL_DATA} ${WRKSRC}/ctl/bits/*.h ${STAGEDIR}${PREFIX}/include/ctl/bits
	${INSTALL_MAN} ${WRKSRC}/docs/man/*.3 ${STAGEDIR}${PREFIX}/share/man/man3

.include <bsd.port.mk>
